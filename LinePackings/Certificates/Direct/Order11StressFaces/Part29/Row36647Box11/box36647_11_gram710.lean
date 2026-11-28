module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram686_right.bind (run row36647Orientation.signs 2 0x8654a451))).map Grid.toRows)
private def box36647_11_gram710_run0 : Option (Grid 11) := box36647_11_gram710_run0Rows.map Grid.ofRows
private theorem box36647_11_gram710_run0_eq : (box36647_11_gram686_right.bind (run row36647Orientation.signs 2 0x8654a451)) = box36647_11_gram710_run0 := by decide +kernel

private theorem box36647_11_gram710_run : box36647_11_gram686_right.bind (run row36647Orientation.signs 2 0x8654a451) = box36647_11_gram710_run0 :=
  box36647_11_gram710_run0_eq

private def box36647_11_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram710_run0 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram710_left : Option (Grid 11) := box36647_11_gram710_leftRows.map Grid.ofRows
private theorem box36647_11_gram710_left_eq : splitChild? row36647Orientation.signs box36647_11_gram710_run0 0 0 4 6 (-174423483979418) false = box36647_11_gram710_left := by decide +kernel

private def box36647_11_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram710_run0 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram710_right : Option (Grid 11) := box36647_11_gram710_rightRows.map Grid.ofRows
private theorem box36647_11_gram710_right_eq : splitChild? row36647Orientation.signs box36647_11_gram710_run0 0 0 4 6 (-174423483979418) true = box36647_11_gram710_right := by decide +kernel

private def box36647_11_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram710_left.bind (run row36647Orientation.signs 8 0x90414051618481a9a961615221a6618481a9a9649154a496986495648654))).map Grid.toRows)
private def box36647_11_gram711_run0 : Option (Grid 11) := box36647_11_gram711_run0Rows.map Grid.ofRows
private theorem box36647_11_gram711_run0_eq : (box36647_11_gram710_left.bind (run row36647Orientation.signs 8 0x90414051618481a9a961615221a6618481a9a9649154a496986495648654)) = box36647_11_gram711_run0 := by decide +kernel

private def box36647_11_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram711_run0.bind (run row36647Orientation.signs 7 0x90414051618481a9a961615221a6))).map Grid.toRows)
private def box36647_11_gram711_run8 : Option (Grid 11) := box36647_11_gram711_run8Rows.map Grid.ofRows
private theorem box36647_11_gram711_run8_eq : (box36647_11_gram711_run0.bind (run row36647Orientation.signs 7 0x90414051618481a9a961615221a6)) = box36647_11_gram711_run8 := by decide +kernel

private theorem box36647_11_gram711_run : box36647_11_gram710_left.bind (run row36647Orientation.signs 15 0x90414051618481a9a961615221a6618481a9a9649154a496986495648654) = box36647_11_gram711_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x90414051618481a9a961615221a6618481a9a9649154a496986495648654 box36647_11_gram711_run0_eq (box36647_11_gram711_run8_eq)

private def box36647_11_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram711_run8 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram711_left : Option (Grid 11) := box36647_11_gram711_leftRows.map Grid.ofRows
private theorem box36647_11_gram711_left_eq : splitChild? row36647Orientation.signs box36647_11_gram711_run8 0 0 5 6 (87089276379343) false = box36647_11_gram711_left := by decide +kernel

private def box36647_11_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram711_run8 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram711_right : Option (Grid 11) := box36647_11_gram711_rightRows.map Grid.ofRows
private theorem box36647_11_gram711_right_eq : splitChild? row36647Orientation.signs box36647_11_gram711_run8 0 0 5 6 (87089276379343) true = box36647_11_gram711_right := by decide +kernel

private def box36647_11_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram711_left.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a67694745142a6a465a265716521656152))).map Grid.toRows)
private def box36647_11_gram712_run0 : Option (Grid 11) := box36647_11_gram712_run0Rows.map Grid.ofRows
private theorem box36647_11_gram712_run0_eq : (box36647_11_gram711_left.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a67694745142a6a465a265716521656152)) = box36647_11_gram712_run0 := by decide +kernel

private def box36647_11_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram712_run0.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a6))).map Grid.toRows)
private def box36647_11_gram712_run8 : Option (Grid 11) := box36647_11_gram712_run8Rows.map Grid.ofRows
private theorem box36647_11_gram712_run8_eq : (box36647_11_gram712_run0.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a6)) = box36647_11_gram712_run8 := by decide +kernel

private def box36647_11_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram712_run8.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_11_gram712_run16 : Option (Grid 11) := box36647_11_gram712_run16Rows.map Grid.ofRows
private theorem box36647_11_gram712_run16_eq : (box36647_11_gram712_run8.bind (run row36647Orientation.signs 8 0x95a69154a961956195a69154a961956195a69154)) = box36647_11_gram712_run16 := by decide +kernel

private def box36647_11_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram712_run16.bind (run row36647Orientation.signs 2 0x95a69154))).map Grid.toRows)
private def box36647_11_gram712_run24 : Option (Grid 11) := box36647_11_gram712_run24Rows.map Grid.ofRows
private theorem box36647_11_gram712_run24_eq : (box36647_11_gram712_run16.bind (run row36647Orientation.signs 2 0x95a69154)) = box36647_11_gram712_run24 := by decide +kernel

private theorem box36647_11_gram712_run : box36647_11_gram711_left.bind (run row36647Orientation.signs 26 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a67694745142a6a465a265716521656152) = box36647_11_gram712_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a67694745142a6a465a265716521656152 box36647_11_gram712_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a6 box36647_11_gram712_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x95a69154a961956195a69154a961956195a69154 box36647_11_gram712_run16_eq (box36647_11_gram712_run24_eq)))

private def box36647_11_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram712_run24 0 0 4 5 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram712_left : Option (Grid 11) := box36647_11_gram712_leftRows.map Grid.ofRows
private theorem box36647_11_gram712_left_eq : splitChild? row36647Orientation.signs box36647_11_gram712_run24 0 0 4 5 (136994537865100) false = box36647_11_gram712_left := by decide +kernel

private def box36647_11_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram712_run24 0 0 4 5 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram712_right : Option (Grid 11) := box36647_11_gram712_rightRows.map Grid.ofRows
private theorem box36647_11_gram712_right_eq : splitChild? row36647Orientation.signs box36647_11_gram712_run24 0 0 4 5 (136994537865100) true = box36647_11_gram712_right := by decide +kernel

private def box36647_11_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram712_left.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a491547691956182a6a465825491547154a05250424251))).map Grid.toRows)
private def box36647_11_gram713_run0 : Option (Grid 11) := box36647_11_gram713_run0Rows.map Grid.ofRows
private theorem box36647_11_gram713_run0_eq : (box36647_11_gram712_left.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a491547691956182a6a465825491547154a05250424251)) = box36647_11_gram713_run0 := by decide +kernel

private def box36647_11_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_run0.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a4915476919561))).map Grid.toRows)
private def box36647_11_gram713_run8 : Option (Grid 11) := box36647_11_gram713_run8Rows.map Grid.ofRows
private theorem box36647_11_gram713_run8_eq : (box36647_11_gram713_run0.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a4915476919561)) = box36647_11_gram713_run8 := by decide +kernel

private def box36647_11_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_run8.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a9619561915471549562))).map Grid.toRows)
private def box36647_11_gram713_run16 : Option (Grid 11) := box36647_11_gram713_run16Rows.map Grid.ofRows
private theorem box36647_11_gram713_run16_eq : (box36647_11_gram713_run8.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a9619561915471549562)) = box36647_11_gram713_run16 := by decide +kernel

private def box36647_11_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_run16.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5))).map Grid.toRows)
private def box36647_11_gram713_run24 : Option (Grid 11) := box36647_11_gram713_run24Rows.map Grid.ofRows
private theorem box36647_11_gram713_run24_eq : (box36647_11_gram713_run16.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5)) = box36647_11_gram713_run24 := by decide +kernel

private def box36647_11_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_run24.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a9619561))).map Grid.toRows)
private def box36647_11_gram713_run32 : Option (Grid 11) := box36647_11_gram713_run32Rows.map Grid.ofRows
private theorem box36647_11_gram713_run32_eq : (box36647_11_gram713_run24.bind (run row36647Orientation.signs 8 0x915471547492437295629561327092a692a49154a0427042a9619561)) = box36647_11_gram713_run32 := by decide +kernel

private def box36647_11_gram713_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_run32.bind (run row36647Orientation.signs 6 0x915471547492437295629561))).map Grid.toRows)
private def box36647_11_gram713_run40 : Option (Grid 11) := box36647_11_gram713_run40Rows.map Grid.ofRows
private theorem box36647_11_gram713_run40_eq : (box36647_11_gram713_run32.bind (run row36647Orientation.signs 6 0x915471547492437295629561)) = box36647_11_gram713_run40 := by decide +kernel

private theorem box36647_11_gram713_run : box36647_11_gram712_left.bind (run row36647Orientation.signs 46 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a491547691956182a6a465825491547154a05250424251) = box36647_11_gram713_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a491547691956182a6a465825491547154a05250424251 box36647_11_gram713_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a4915476919561 box36647_11_gram713_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a9619561915471549562 box36647_11_gram713_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5 box36647_11_gram713_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x915471547492437295629561327092a692a49154a0427042a9619561 box36647_11_gram713_run32_eq (box36647_11_gram713_run40_eq)))))

private def box36647_11_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram713_run40 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram713_left : Option (Grid 11) := box36647_11_gram713_leftRows.map Grid.ofRows
private theorem box36647_11_gram713_left_eq : splitChild? row36647Orientation.signs box36647_11_gram713_run40 0 0 4 6 (-186899799350857) false = box36647_11_gram713_left := by decide +kernel

private def box36647_11_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram713_run40 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram713_right : Option (Grid 11) := box36647_11_gram713_rightRows.map Grid.ofRows
private theorem box36647_11_gram713_right_eq : splitChild? row36647Orientation.signs box36647_11_gram713_run40 0 0 4 6 (-186899799350857) true = box36647_11_gram713_right := by decide +kernel

private def box36647_11_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_left.bind (run row36647Orientation.signs 8 0x807370828742804287327032324080a943a890a882a642a6a4967496a465a084865480738742a34270427691))).map Grid.toRows)
private def box36647_11_gram714_run0 : Option (Grid 11) := box36647_11_gram714_run0Rows.map Grid.ofRows
private theorem box36647_11_gram714_run0_eq : (box36647_11_gram713_left.bind (run row36647Orientation.signs 8 0x807370828742804287327032324080a943a890a882a642a6a4967496a465a084865480738742a34270427691)) = box36647_11_gram714_run0 := by decide +kernel

private def box36647_11_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram714_run0.bind (run row36647Orientation.signs 8 0x807370828742804287327032324080a943a890a882a642a6a4967496))).map Grid.toRows)
private def box36647_11_gram714_run8 : Option (Grid 11) := box36647_11_gram714_run8Rows.map Grid.ofRows
private theorem box36647_11_gram714_run8_eq : (box36647_11_gram714_run0.bind (run row36647Orientation.signs 8 0x807370828742804287327032324080a943a890a882a642a6a4967496)) = box36647_11_gram714_run8 := by decide +kernel

private def box36647_11_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram714_run8.bind (run row36647Orientation.signs 6 0x807370828742804287327032))).map Grid.toRows)
private def box36647_11_gram714_run16 : Option (Grid 11) := box36647_11_gram714_run16Rows.map Grid.ofRows
private theorem box36647_11_gram714_run16_eq : (box36647_11_gram714_run8.bind (run row36647Orientation.signs 6 0x807370828742804287327032)) = box36647_11_gram714_run16 := by decide +kernel

private theorem box36647_11_gram714_run : box36647_11_gram713_left.bind (run row36647Orientation.signs 22 0x807370828742804287327032324080a943a890a882a642a6a4967496a465a084865480738742a34270427691) = box36647_11_gram714_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x807370828742804287327032324080a943a890a882a642a6a4967496a465a084865480738742a34270427691 box36647_11_gram714_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x807370828742804287327032324080a943a890a882a642a6a4967496 box36647_11_gram714_run8_eq (box36647_11_gram714_run16_eq))

def box36647_11_gram714 : Tree 11 := .close 22 0x807370828742804287327032324080a943a890a882a642a6a4967496a465a084865480738742a34270427691
private theorem box36647_11_gram714_checked : box36647_11_gram714.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram713_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram714_run (by decide +kernel)

private def box36647_11_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram713_right.bind (run row36647Orientation.signs 8 0x80737082874280428732324042a680738742))).map Grid.toRows)
private def box36647_11_gram715_run0 : Option (Grid 11) := box36647_11_gram715_run0Rows.map Grid.ofRows
private theorem box36647_11_gram715_run0_eq : (box36647_11_gram713_right.bind (run row36647Orientation.signs 8 0x80737082874280428732324042a680738742)) = box36647_11_gram715_run0 := by decide +kernel

private def box36647_11_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram715_run0.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_11_gram715_run8 : Option (Grid 11) := box36647_11_gram715_run8Rows.map Grid.ofRows
private theorem box36647_11_gram715_run8_eq : (box36647_11_gram715_run0.bind (run row36647Orientation.signs 1 0x8073)) = box36647_11_gram715_run8 := by decide +kernel

private theorem box36647_11_gram715_run : box36647_11_gram713_right.bind (run row36647Orientation.signs 9 0x80737082874280428732324042a680738742) = box36647_11_gram715_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x80737082874280428732324042a680738742 box36647_11_gram715_run0_eq (box36647_11_gram715_run8_eq)

def box36647_11_gram715 : Tree 11 := .close 9 0x80737082874280428732324042a680738742
private theorem box36647_11_gram715_checked : box36647_11_gram715.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram713_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram715_run (by decide +kernel)

def box36647_11_gram713 : Tree 11 := .split 46 0x915471547492437295629561327092a692a49154a0427042a961956142a6a47591547492956292a6749672a5a765a7917691a96195619154715495629561405192a6749692a491547691956182a6a465825491547154a05250424251 4 6 (-186899799350857) box36647_11_gram714 box36647_11_gram715
private theorem box36647_11_gram713_checked : box36647_11_gram713.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram712_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram713_run box36647_11_gram713_left_eq box36647_11_gram713_right_eq box36647_11_gram714_checked box36647_11_gram715_checked

private def box36647_11_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram712_right.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a465865482549154715443725042956174514251))).map Grid.toRows)
private def box36647_11_gram716_run0 : Option (Grid 11) := box36647_11_gram716_run0Rows.map Grid.ofRows
private theorem box36647_11_gram716_run0_eq : (box36647_11_gram712_right.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a465865482549154715443725042956174514251)) = box36647_11_gram716_run0 := by decide +kernel

private def box36647_11_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram716_run0.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a4658654))).map Grid.toRows)
private def box36647_11_gram716_run8 : Option (Grid 11) := box36647_11_gram716_run8Rows.map Grid.ofRows
private theorem box36647_11_gram716_run8_eq : (box36647_11_gram716_run0.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a4658654)) = box36647_11_gram716_run8 := by decide +kernel

private def box36647_11_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram716_run8.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382))).map Grid.toRows)
private def box36647_11_gram716_run16 : Option (Grid 11) := box36647_11_gram716_run16Rows.map Grid.ofRows
private theorem box36647_11_gram716_run16_eq : (box36647_11_gram716_run8.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382)) = box36647_11_gram716_run16 := by decide +kernel

private def box36647_11_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram716_run16.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372))).map Grid.toRows)
private def box36647_11_gram716_run24 : Option (Grid 11) := box36647_11_gram716_run24Rows.map Grid.ofRows
private theorem box36647_11_gram716_run24_eq : (box36647_11_gram716_run16.bind (run row36647Orientation.signs 8 0x8294827442934273749274829382438298729372)) = box36647_11_gram716_run24 := by decide +kernel

private def box36647_11_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram716_run24.bind (run row36647Orientation.signs 2 0x82948274))).map Grid.toRows)
private def box36647_11_gram716_run32 : Option (Grid 11) := box36647_11_gram716_run32Rows.map Grid.ofRows
private theorem box36647_11_gram716_run32_eq : (box36647_11_gram716_run24.bind (run row36647Orientation.signs 2 0x82948274)) = box36647_11_gram716_run32 := by decide +kernel

private theorem box36647_11_gram716_run : box36647_11_gram712_right.bind (run row36647Orientation.signs 34 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a465865482549154715443725042956174514251) = box36647_11_gram716_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a465865482549154715443725042956174514251 box36647_11_gram716_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a4658654 box36647_11_gram716_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382 box36647_11_gram716_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8294827442934273749274829382438298729372 box36647_11_gram716_run24_eq (box36647_11_gram716_run32_eq))))

def box36647_11_gram716 : Tree 11 := .close 34 0x8294827442934273749274829382438298729372873232407496429672a5a76592a44382a7917691a961405192a682a6a465865482549154715443725042956174514251
private theorem box36647_11_gram716_checked : box36647_11_gram716.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram712_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram716_run (by decide +kernel)

def box36647_11_gram712 : Tree 11 := .split 26 0x95a69154a961956195a69154a961956195a69154a96195619154956195a69154a96195a67694745142a6a465a265716521656152 4 5 (136994537865100) box36647_11_gram713 box36647_11_gram716
private theorem box36647_11_gram712_checked : box36647_11_gram712.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram711_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram712_run box36647_11_gram712_left_eq box36647_11_gram712_right_eq box36647_11_gram713_checked box36647_11_gram716_checked

private def box36647_11_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram711_right.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a47694825474514251312082a6a465a26571652165956486546152))).map Grid.toRows)
private def box36647_11_gram717_run0 : Option (Grid 11) := box36647_11_gram717_run0Rows.map Grid.ofRows
private theorem box36647_11_gram717_run0_eq : (box36647_11_gram711_right.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a47694825474514251312082a6a465a26571652165956486546152)) = box36647_11_gram717_run0 := by decide +kernel

private def box36647_11_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run0.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a476948254745142513120))).map Grid.toRows)
private def box36647_11_gram717_run8 : Option (Grid 11) := box36647_11_gram717_run8Rows.map Grid.ofRows
private theorem box36647_11_gram717_run8_eq : (box36647_11_gram717_run0.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a476948254745142513120)) = box36647_11_gram717_run8 := by decide +kernel

private def box36647_11_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run8.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a96195614051715474965042769191547154956174967694915495627496))).map Grid.toRows)
private def box36647_11_gram717_run16 : Option (Grid 11) := box36647_11_gram717_run16Rows.map Grid.ofRows
private theorem box36647_11_gram717_run16_eq : (box36647_11_gram717_run8.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a96195614051715474965042769191547154956174967694915495627496)) = box36647_11_gram717_run16 := by decide +kernel

private def box36647_11_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run16.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691))).map Grid.toRows)
private def box36647_11_gram717_run24 : Option (Grid 11) := box36647_11_gram717_run24Rows.map Grid.ofRows
private theorem box36647_11_gram717_run24_eq : (box36647_11_gram717_run16.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691)) = box36647_11_gram717_run24 := by decide +kernel

private def box36647_11_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run24.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a791))).map Grid.toRows)
private def box36647_11_gram717_run32 : Option (Grid 11) := box36647_11_gram717_run32Rows.map Grid.ofRows
private theorem box36647_11_gram717_run32_eq : (box36647_11_gram717_run24.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a791)) = box36647_11_gram717_run32 := by decide +kernel

private def box36647_11_gram717_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run32.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475))).map Grid.toRows)
private def box36647_11_gram717_run40 : Option (Grid 11) := box36647_11_gram717_run40Rows.map Grid.ofRows
private theorem box36647_11_gram717_run40_eq : (box36647_11_gram717_run32.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475)) = box36647_11_gram717_run40 := by decide +kernel

private def box36647_11_gram717_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run40.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a961324091547154))).map Grid.toRows)
private def box36647_11_gram717_run48 : Option (Grid 11) := box36647_11_gram717_run48Rows.map Grid.ofRows
private theorem box36647_11_gram717_run48_eq : (box36647_11_gram717_run40.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a961324091547154)) = box36647_11_gram717_run48 := by decide +kernel

private def box36647_11_gram717_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run48.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a7858694769463849174715482737482438298726372))).map Grid.toRows)
private def box36647_11_gram717_run56 : Option (Grid 11) := box36647_11_gram717_run56Rows.map Grid.ofRows
private theorem box36647_11_gram717_run56_eq : (box36647_11_gram717_run48.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a7858694769463849174715482737482438298726372)) = box36647_11_gram717_run56 := by decide +kernel

private def box36647_11_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run56.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694))).map Grid.toRows)
private def box36647_11_gram717_run64 : Option (Grid 11) := box36647_11_gram717_run64Rows.map Grid.ofRows
private theorem box36647_11_gram717_run64_eq : (box36647_11_gram717_run56.bind (run row36647Orientation.signs 8 0x321021a9328782a6317672a5a78586947694)) = box36647_11_gram717_run64 := by decide +kernel

private def box36647_11_gram717_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram717_run64.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_11_gram717_run72 : Option (Grid 11) := box36647_11_gram717_run72Rows.map Grid.ofRows
private theorem box36647_11_gram717_run72_eq : (box36647_11_gram717_run64.bind (run row36647Orientation.signs 1 0x3210)) = box36647_11_gram717_run72 := by decide +kernel

private theorem box36647_11_gram717_run : box36647_11_gram711_right.bind (run row36647Orientation.signs 73 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a47694825474514251312082a6a465a26571652165956486546152) = box36647_11_gram717_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a47694825474514251312082a6a465a26571652165956486546152 box36647_11_gram717_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a476948254745142513120 box36647_11_gram717_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a96195614051715474965042769191547154956174967694915495627496 box36647_11_gram717_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691 box36647_11_gram717_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a791 box36647_11_gram717_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475 box36647_11_gram717_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a961324091547154 box36647_11_gram717_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x321021a9328782a6317672a5a7858694769463849174715482737482438298726372 box36647_11_gram717_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x321021a9328782a6317672a5a78586947694 box36647_11_gram717_run64_eq (box36647_11_gram717_run72_eq)))))))))

def box36647_11_gram717 : Tree 11 := .close 73 0x321021a9328782a6317672a5a78586947694638491747154827374824382987263724372874287327691a96132409154715474924382956285424296927692a4a475a765769474924372749672a5a765a7917691a961956140517154749650427691915471549561749676949154956274964296927692a47694825474514251312082a6a465a26571652165956486546152
private theorem box36647_11_gram717_checked : box36647_11_gram717.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram711_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram717_run (by decide +kernel)

def box36647_11_gram711 : Tree 11 := .split 15 0x90414051618481a9a961615221a6618481a9a9649154a496986495648654 5 6 (87089276379343) box36647_11_gram712 box36647_11_gram717
private theorem box36647_11_gram711_checked : box36647_11_gram711.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram710_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram711_run box36647_11_gram711_left_eq box36647_11_gram711_right_eq box36647_11_gram712_checked box36647_11_gram717_checked

private def box36647_11_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram710_right.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184615281a921a9915442a6a96498649564))).map Grid.toRows)
private def box36647_11_gram718_run0 : Option (Grid 11) := box36647_11_gram718_run0Rows.map Grid.ofRows
private theorem box36647_11_gram718_run0_eq : (box36647_11_gram710_right.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184615281a921a9915442a6a96498649564)) = box36647_11_gram718_run0 := by decide +kernel

private def box36647_11_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_run0.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184))).map Grid.toRows)
private def box36647_11_gram718_run8 : Option (Grid 11) := box36647_11_gram718_run8Rows.map Grid.ofRows
private theorem box36647_11_gram718_run8_eq : (box36647_11_gram718_run0.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184)) = box36647_11_gram718_run8 := by decide +kernel

private def box36647_11_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_run8.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a9))).map Grid.toRows)
private def box36647_11_gram718_run16 : Option (Grid 11) := box36647_11_gram718_run16Rows.map Grid.ofRows
private theorem box36647_11_gram718_run16_eq : (box36647_11_gram718_run8.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a9)) = box36647_11_gram718_run16 := by decide +kernel

private def box36647_11_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_run16.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a9))).map Grid.toRows)
private def box36647_11_gram718_run24 : Option (Grid 11) := box36647_11_gram718_run24Rows.map Grid.ofRows
private theorem box36647_11_gram718_run24_eq : (box36647_11_gram718_run16.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a9)) = box36647_11_gram718_run24 := by decide +kernel

private def box36647_11_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_run24.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9))).map Grid.toRows)
private def box36647_11_gram718_run32 : Option (Grid 11) := box36647_11_gram718_run32Rows.map Grid.ofRows
private theorem box36647_11_gram718_run32_eq : (box36647_11_gram718_run24.bind (run row36647Orientation.signs 8 0x9164504242512165769461847154745181a9)) = box36647_11_gram718_run32 := by decide +kernel

private def box36647_11_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_run32.bind (run row36647Orientation.signs 1 0x9164))).map Grid.toRows)
private def box36647_11_gram718_run40 : Option (Grid 11) := box36647_11_gram718_run40Rows.map Grid.ofRows
private theorem box36647_11_gram718_run40_eq : (box36647_11_gram718_run32.bind (run row36647Orientation.signs 1 0x9164)) = box36647_11_gram718_run40 := by decide +kernel

private theorem box36647_11_gram718_run : box36647_11_gram710_right.bind (run row36647Orientation.signs 41 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184615281a921a9915442a6a96498649564) = box36647_11_gram718_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184615281a921a9915442a6a96498649564 box36647_11_gram718_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184 box36647_11_gram718_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a9 box36647_11_gram718_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a9 box36647_11_gram718_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x9164504242512165769461847154745181a9 box36647_11_gram718_run32_eq (box36647_11_gram718_run40_eq)))))

private def box36647_11_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram718_run40 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram718_left : Option (Grid 11) := box36647_11_gram718_leftRows.map Grid.ofRows
private theorem box36647_11_gram718_left_eq : splitChild? row36647Orientation.signs box36647_11_gram718_run40 0 0 5 6 (87089276379343) false = box36647_11_gram718_left := by decide +kernel

private def box36647_11_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram718_run40 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram718_right : Option (Grid 11) := box36647_11_gram718_rightRows.map Grid.ofRows
private theorem box36647_11_gram718_right_eq : splitChild? row36647Orientation.signs box36647_11_gram718_run40 0 0 5 6 (87089276379343) true = box36647_11_gram718_right := by decide +kernel

private def box36647_11_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_left.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451425142a6a265a1657165216591646152))).map Grid.toRows)
private def box36647_11_gram719_run0 : Option (Grid 11) := box36647_11_gram719_run0Rows.map Grid.ofRows
private theorem box36647_11_gram719_run0_eq : (box36647_11_gram718_left.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451425142a6a265a1657165216591646152)) = box36647_11_gram719_run0 := by decide +kernel

private def box36647_11_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451))).map Grid.toRows)
private def box36647_11_gram719_run8 : Option (Grid 11) := box36647_11_gram719_run8Rows.map Grid.ofRows
private theorem box36647_11_gram719_run8_eq : (box36647_11_gram719_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451)) = box36647_11_gram719_run8 := by decide +kernel

private def box36647_11_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a6))).map Grid.toRows)
private def box36647_11_gram719_run16 : Option (Grid 11) := box36647_11_gram719_run16Rows.map Grid.ofRows
private theorem box36647_11_gram719_run16_eq : (box36647_11_gram719_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a6)) = box36647_11_gram719_run16 := by decide +kernel

private def box36647_11_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run16.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a791769140514296))).map Grid.toRows)
private def box36647_11_gram719_run24 : Option (Grid 11) := box36647_11_gram719_run24Rows.map Grid.ofRows
private theorem box36647_11_gram719_run24_eq : (box36647_11_gram719_run16.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a791769140514296)) = box36647_11_gram719_run24 := by decide +kernel

private def box36647_11_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run24.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a4))).map Grid.toRows)
private def box36647_11_gram719_run32 : Option (Grid 11) := box36647_11_gram719_run32Rows.map Grid.ofRows
private theorem box36647_11_gram719_run32_eq : (box36647_11_gram719_run24.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a4)) = box36647_11_gram719_run32 := by decide +kernel

private def box36647_11_gram719_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run32.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372))).map Grid.toRows)
private def box36647_11_gram719_run40 : Option (Grid 11) := box36647_11_gram719_run40Rows.map Grid.ofRows
private theorem box36647_11_gram719_run40_eq : (box36647_11_gram719_run32.bind (run row36647Orientation.signs 8 0x874374824382437287428732324082a686a4749243824372)) = box36647_11_gram719_run40 := by decide +kernel

private def box36647_11_gram719_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram719_run40.bind (run row36647Orientation.signs 4 0x8743748243824372))).map Grid.toRows)
private def box36647_11_gram719_run48 : Option (Grid 11) := box36647_11_gram719_run48Rows.map Grid.ofRows
private theorem box36647_11_gram719_run48_eq : (box36647_11_gram719_run40.bind (run row36647Orientation.signs 4 0x8743748243824372)) = box36647_11_gram719_run48 := by decide +kernel

private theorem box36647_11_gram719_run : box36647_11_gram718_left.bind (run row36647Orientation.signs 52 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451425142a6a265a1657165216591646152) = box36647_11_gram719_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451425142a6a265a1657165216591646152 box36647_11_gram719_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451 box36647_11_gram719_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a6 box36647_11_gram719_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a791769140514296 box36647_11_gram719_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a4 box36647_11_gram719_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x874374824382437287428732324082a686a4749243824372 box36647_11_gram719_run40_eq (box36647_11_gram719_run48_eq))))))

def box36647_11_gram719 : Tree 11 := .close 52 0x874374824382437287428732324082a686a4749243824372a4624051327082a6429672a5a76586a492a4a46270425042a79176914051429672a5719592a4a462a4525042a79195a692a642a682547154a452a96195617451425142a6a265a1657165216591646152
private theorem box36647_11_gram719_checked : box36647_11_gram719.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram718_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram719_run (by decide +kernel)

private def box36647_11_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram718_right.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265a1657165216591646152a791a9614051))).map Grid.toRows)
private def box36647_11_gram720_run0 : Option (Grid 11) := box36647_11_gram720_run0Rows.map Grid.ofRows
private theorem box36647_11_gram720_run0_eq : (box36647_11_gram718_right.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265a1657165216591646152a791a9614051)) = box36647_11_gram720_run0 := by decide +kernel

private def box36647_11_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram720_run0.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265))).map Grid.toRows)
private def box36647_11_gram720_run8 : Option (Grid 11) := box36647_11_gram720_run8Rows.map Grid.ofRows
private theorem box36647_11_gram720_run8_eq : (box36647_11_gram720_run0.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265)) = box36647_11_gram720_run8 := by decide +kernel

private def box36647_11_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram720_run8.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a6429671958254437295625042))).map Grid.toRows)
private def box36647_11_gram720_run16 : Option (Grid 11) := box36647_11_gram720_run16Rows.map Grid.ofRows
private theorem box36647_11_gram720_run16_eq : (box36647_11_gram720_run8.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051324082a6429671958254437295625042)) = box36647_11_gram720_run16 := by decide +kernel

private def box36647_11_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram720_run16.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051))).map Grid.toRows)
private def box36647_11_gram720_run24 : Option (Grid 11) := box36647_11_gram720_run24Rows.map Grid.ofRows
private theorem box36647_11_gram720_run24_eq : (box36647_11_gram720_run16.bind (run row36647Orientation.signs 8 0x749274828732324074964296927672a5a7654382a79176914051)) = box36647_11_gram720_run24 := by decide +kernel

private def box36647_11_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram720_run24.bind (run row36647Orientation.signs 5 0x74927482873232407496))).map Grid.toRows)
private def box36647_11_gram720_run32 : Option (Grid 11) := box36647_11_gram720_run32Rows.map Grid.ofRows
private theorem box36647_11_gram720_run32_eq : (box36647_11_gram720_run24.bind (run row36647Orientation.signs 5 0x74927482873232407496)) = box36647_11_gram720_run32 := by decide +kernel

private theorem box36647_11_gram720_run : box36647_11_gram718_right.bind (run row36647Orientation.signs 37 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265a1657165216591646152a791a9614051) = box36647_11_gram720_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265a1657165216591646152a791a9614051 box36647_11_gram720_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265 box36647_11_gram720_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x749274828732324074964296927672a5a7654382a79176914051324082a6429671958254437295625042 box36647_11_gram720_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x749274828732324074964296927672a5a7654382a79176914051 box36647_11_gram720_run24_eq (box36647_11_gram720_run32_eq))))

def box36647_11_gram720 : Tree 11 := .close 37 0x749274828732324074964296927672a5a7654382a79176914051324082a642967195825443729562504292a1869195617451425142a672a5a265a1657165216591646152a791a9614051
private theorem box36647_11_gram720_checked : box36647_11_gram720.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram718_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram720_run (by decide +kernel)

def box36647_11_gram718 : Tree 11 := .split 41 0x9164504242512165769461847154745181a9716591646152a96121a66184615281a921a66184a96181a961846152a96181a921a66184a96181a96152a96121a66184615281a921a9915442a6a96498649564 5 6 (87089276379343) box36647_11_gram719 box36647_11_gram720
private theorem box36647_11_gram718_checked : box36647_11_gram718.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram710_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram718_run box36647_11_gram718_left_eq box36647_11_gram718_right_eq box36647_11_gram719_checked box36647_11_gram720_checked

def box36647_11_gram710 : Tree 11 := .split 2 0x8654a451 4 6 (-174423483979418) box36647_11_gram711 box36647_11_gram718
theorem box36647_11_gram710_checked : box36647_11_gram710.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram686_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram710_run box36647_11_gram710_left_eq box36647_11_gram710_right_eq box36647_11_gram711_checked box36647_11_gram718_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
