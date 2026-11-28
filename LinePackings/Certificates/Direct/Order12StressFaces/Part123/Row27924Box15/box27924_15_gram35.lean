module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram17_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_15_gram35_run0 : Option (Grid 12) := box27924_15_gram35_run0Rows.map Grid.ofRows
private theorem box27924_15_gram35_run0_eq : (box27924_15_gram17_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_15_gram35_run0 := by decide +kernel

private theorem box27924_15_gram35_run : box27924_15_gram17_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_15_gram35_run0 :=
  box27924_15_gram35_run0_eq

private def box27924_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram35_run0 0 0 3 7 (48103580766648) false).map Grid.toRows)
private def box27924_15_gram35_left : Option (Grid 12) := box27924_15_gram35_leftRows.map Grid.ofRows
private theorem box27924_15_gram35_left_eq : splitChild? row27924Orientation.signs box27924_15_gram35_run0 0 0 3 7 (48103580766648) false = box27924_15_gram35_left := by decide +kernel

private def box27924_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram35_run0 0 0 3 7 (48103580766648) true).map Grid.toRows)
private def box27924_15_gram35_right : Option (Grid 12) := box27924_15_gram35_rightRows.map Grid.ofRows
private theorem box27924_15_gram35_right_eq : splitChild? row27924Orientation.signs box27924_15_gram35_run0 0 0 3 7 (48103580766648) true = box27924_15_gram35_right := by decide +kernel

private def box27924_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram35_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753))).map Grid.toRows)
private def box27924_15_gram36_run0 : Option (Grid 12) := box27924_15_gram36_run0Rows.map Grid.ofRows
private theorem box27924_15_gram36_run0_eq : (box27924_15_gram35_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753)) = box27924_15_gram36_run0 := by decide +kernel

private theorem box27924_15_gram36_run : box27924_15_gram35_left.bind (run row27924Orientation.signs 6 0x9287437591b39783b173b753) = box27924_15_gram36_run0 :=
  box27924_15_gram36_run0_eq

private def box27924_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram36_run0 0 0 1 7 (-81569979923895) false).map Grid.toRows)
private def box27924_15_gram36_left : Option (Grid 12) := box27924_15_gram36_leftRows.map Grid.ofRows
private theorem box27924_15_gram36_left_eq : splitChild? row27924Orientation.signs box27924_15_gram36_run0 0 0 1 7 (-81569979923895) false = box27924_15_gram36_left := by decide +kernel

private def box27924_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram36_run0 0 0 1 7 (-81569979923895) true).map Grid.toRows)
private def box27924_15_gram36_right : Option (Grid 12) := box27924_15_gram36_rightRows.map Grid.ofRows
private theorem box27924_15_gram36_right_eq : splitChild? row27924Orientation.signs box27924_15_gram36_run0 0 0 1 7 (-81569979923895) true = box27924_15_gram36_right := by decide +kernel

private def box27924_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram36_left.bind (run row27924Orientation.signs 4 0x5031534154714371))).map Grid.toRows)
private def box27924_15_gram37_run0 : Option (Grid 12) := box27924_15_gram37_run0Rows.map Grid.ofRows
private theorem box27924_15_gram37_run0_eq : (box27924_15_gram36_left.bind (run row27924Orientation.signs 4 0x5031534154714371)) = box27924_15_gram37_run0 := by decide +kernel

private theorem box27924_15_gram37_run : box27924_15_gram36_left.bind (run row27924Orientation.signs 4 0x5031534154714371) = box27924_15_gram37_run0 :=
  box27924_15_gram37_run0_eq

private def box27924_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram37_run0 0 0 3 7 (38989976360125) false).map Grid.toRows)
private def box27924_15_gram37_left : Option (Grid 12) := box27924_15_gram37_leftRows.map Grid.ofRows
private theorem box27924_15_gram37_left_eq : splitChild? row27924Orientation.signs box27924_15_gram37_run0 0 0 3 7 (38989976360125) false = box27924_15_gram37_left := by decide +kernel

private def box27924_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram37_run0 0 0 3 7 (38989976360125) true).map Grid.toRows)
private def box27924_15_gram37_right : Option (Grid 12) := box27924_15_gram37_rightRows.map Grid.ofRows
private theorem box27924_15_gram37_right_eq : splitChild? row27924Orientation.signs box27924_15_gram37_run0 0 0 3 7 (38989976360125) true = box27924_15_gram37_right := by decide +kernel

private def box27924_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram37_left.bind (run row27924Orientation.signs 32 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2b397b273b7536352605297819471b397527391732173b753b25363729781a5418541a041504140313270b397b475a18497838473917381735073b75343717031))).map Grid.toRows)
private def box27924_15_gram38_run0 : Option (Grid 12) := box27924_15_gram38_run0Rows.map Grid.ofRows
private theorem box27924_15_gram38_run0_eq : (box27924_15_gram37_left.bind (run row27924Orientation.signs 32 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2b397b273b7536352605297819471b397527391732173b753b25363729781a5418541a041504140313270b397b475a18497838473917381735073b75343717031)) = box27924_15_gram38_run0 := by decide +kernel

private def box27924_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram38_run0.bind (run row27924Orientation.signs 32 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2))).map Grid.toRows)
private def box27924_15_gram38_run32 : Option (Grid 12) := box27924_15_gram38_run32Rows.map Grid.ofRows
private theorem box27924_15_gram38_run32_eq : (box27924_15_gram38_run0.bind (run row27924Orientation.signs 32 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2)) = box27924_15_gram38_run32 := by decide +kernel

private def box27924_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram38_run32.bind (run row27924Orientation.signs 10 0x63a992b6b26576b365b39652a3526352a29165b3))).map Grid.toRows)
private def box27924_15_gram38_run64 : Option (Grid 12) := box27924_15_gram38_run64Rows.map Grid.ofRows
private theorem box27924_15_gram38_run64_eq : (box27924_15_gram38_run32.bind (run row27924Orientation.signs 10 0x63a992b6b26576b365b39652a3526352a29165b3)) = box27924_15_gram38_run64 := by decide +kernel

private theorem box27924_15_gram38_run : box27924_15_gram37_left.bind (run row27924Orientation.signs 74 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2b397b273b7536352605297819471b397527391732173b753b25363729781a5418541a041504140313270b397b475a18497838473917381735073b75343717031) = box27924_15_gram38_run64 :=
  run_from_eq row27924Orientation.signs 32 42 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2b397b273b7536352605297819471b397527391732173b753b25363729781a5418541a041504140313270b397b475a18497838473917381735073b75343717031 box27924_15_gram38_run0_eq (run_from_eq row27924Orientation.signs 32 10 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2 box27924_15_gram38_run32_eq (box27924_15_gram38_run64_eq))

private def box27924_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram38_run64 0 0 1 7 (-86739340720924) false).map Grid.toRows)
private def box27924_15_gram38_left : Option (Grid 12) := box27924_15_gram38_leftRows.map Grid.ofRows
private theorem box27924_15_gram38_left_eq : splitChild? row27924Orientation.signs box27924_15_gram38_run64 0 0 1 7 (-86739340720924) false = box27924_15_gram38_left := by decide +kernel

private def box27924_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram38_run64 0 0 1 7 (-86739340720924) true).map Grid.toRows)
private def box27924_15_gram38_right : Option (Grid 12) := box27924_15_gram38_rightRows.map Grid.ofRows
private theorem box27924_15_gram38_right_eq : splitChild? row27924Orientation.signs box27924_15_gram38_run64 0 0 1 7 (-86739340720924) true = box27924_15_gram38_right := by decide +kernel

private def box27924_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram38_left.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a352635297819471974153415041403194a03270a740a540b39763a5a265a065a584a08476b365b3a7938573847352739173817380735073b7536072a5626352a2919781857154715371437170312190))).map Grid.toRows)
private def box27924_15_gram39_run0 : Option (Grid 12) := box27924_15_gram39_run0Rows.map Grid.ofRows
private theorem box27924_15_gram39_run0_eq : (box27924_15_gram38_left.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a352635297819471974153415041403194a03270a740a540b39763a5a265a065a584a08476b365b3a7938573847352739173817380735073b7536072a5626352a2919781857154715371437170312190)) = box27924_15_gram39_run0 := by decide +kernel

private def box27924_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram39_run0.bind (run row27924Orientation.signs 20 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a3526352978194719741534150414031))).map Grid.toRows)
private def box27924_15_gram39_run32 : Option (Grid 12) := box27924_15_gram39_run32Rows.map Grid.ofRows
private theorem box27924_15_gram39_run32_eq : (box27924_15_gram39_run0.bind (run row27924Orientation.signs 20 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a3526352978194719741534150414031)) = box27924_15_gram39_run32 := by decide +kernel

private theorem box27924_15_gram39_run : box27924_15_gram38_left.bind (run row27924Orientation.signs 52 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a352635297819471974153415041403194a03270a740a540b39763a5a265a065a584a08476b365b3a7938573847352739173817380735073b7536072a5626352a2919781857154715371437170312190) = box27924_15_gram39_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a352635297819471974153415041403194a03270a740a540b39763a5a265a065a584a08476b365b3a7938573847352739173817380735073b7536072a5626352a2919781857154715371437170312190 box27924_15_gram39_run0_eq (box27924_15_gram39_run32_eq)

def box27924_15_gram39 : Tree 12 := .close 52 0xa06560a4a094a57465b365a3a7939073a5636453a0726072a352635297819471974153415041403194a03270a740a540b39763a5a265a065a584a08476b365b3a7938573847352739173817380735073b7536072a5626352a2919781857154715371437170312190
private theorem box27924_15_gram39_checked : box27924_15_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram39_run (by decide +kernel)

private def box27924_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram38_right.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265a065a584a184a084a57476b365b3a793908385738473b27352739173817380735073b753605360729652a3526352a29197818571547153714371507170312190))).map Grid.toRows)
private def box27924_15_gram40_run0 : Option (Grid 12) := box27924_15_gram40_run0Rows.map Grid.ofRows
private theorem box27924_15_gram40_run0_eq : (box27924_15_gram38_right.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265a065a584a184a084a57476b365b3a793908385738473b27352739173817380735073b753605360729652a3526352a29197818571547153714371507170312190)) = box27924_15_gram40_run0 := by decide +kernel

private def box27924_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram40_run0.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265))).map Grid.toRows)
private def box27924_15_gram40_run32 : Option (Grid 12) := box27924_15_gram40_run32Rows.map Grid.ofRows
private theorem box27924_15_gram40_run32_eq : (box27924_15_gram40_run0.bind (run row27924Orientation.signs 32 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265)) = box27924_15_gram40_run32 := by decide +kernel

private def box27924_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram40_run32.bind (run row27924Orientation.signs 1 0xa065))).map Grid.toRows)
private def box27924_15_gram40_run64 : Option (Grid 12) := box27924_15_gram40_run64Rows.map Grid.ofRows
private theorem box27924_15_gram40_run64_eq : (box27924_15_gram40_run32.bind (run row27924Orientation.signs 1 0xa065)) = box27924_15_gram40_run64 := by decide +kernel

private theorem box27924_15_gram40_run : box27924_15_gram38_right.bind (run row27924Orientation.signs 65 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265a065a584a184a084a57476b365b3a793908385738473b27352739173817380735073b753605360729652a3526352a29197818571547153714371507170312190) = box27924_15_gram40_run64 :=
  run_from_eq row27924Orientation.signs 32 33 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265a065a584a184a084a57476b365b3a793908385738473b27352739173817380735073b753605360729652a3526352a29197818571547153714371507170312190 box27924_15_gram40_run0_eq (run_from_eq row27924Orientation.signs 32 1 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265 box27924_15_gram40_run32_eq (box27924_15_gram40_run64_eq))

def box27924_15_gram40 : Tree 12 := .close 65 0xa06560a4a094a57465b3a79364a2a0726072a562a3526352a29197819471534150414231403194a0219092703270a5606450a740a54060a9b39792b663a5b265a265a065a584a184a084a57476b365b3a793908385738473b27352739173817380735073b753605360729652a3526352a29197818571547153714371507170312190
private theorem box27924_15_gram40_checked : box27924_15_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram40_run (by decide +kernel)

def box27924_15_gram38 : Tree 12 := .split 74 0x63a992b6b26576b365b39652a3526352a29165b363a992b69652a3526352962165b3a2536352615265b3635265b3a3526352a57465b36350a2b6ba8465b360b29541b397b8739573b27392739173b073b75365b2b397b273b7536352605297819471b397527391732173b753b25363729781a5418541a041504140313270b397b475a18497838473917381735073b75343717031 1 7 (-86739340720924) box27924_15_gram39 box27924_15_gram40
private theorem box27924_15_gram38_checked : box27924_15_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram38_run box27924_15_gram38_left_eq box27924_15_gram38_right_eq box27924_15_gram39_checked box27924_15_gram40_checked

private def box27924_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram37_right.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a574a793b873b2739273527391732173b753847153413270b897b397b475a38497838173b75343717031))).map Grid.toRows)
private def box27924_15_gram41_run0 : Option (Grid 12) := box27924_15_gram41_run0Rows.map Grid.ofRows
private theorem box27924_15_gram41_run0_eq : (box27924_15_gram37_right.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a574a793b873b2739273527391732173b753847153413270b897b397b475a38497838173b75343717031)) = box27924_15_gram41_run0 := by decide +kernel

private def box27924_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram41_run0.bind (run row27924Orientation.signs 4 0x7321321021a9a2b6))).map Grid.toRows)
private def box27924_15_gram41_run32 : Option (Grid 12) := box27924_15_gram41_run32Rows.map Grid.ofRows
private theorem box27924_15_gram41_run32_eq : (box27924_15_gram41_run0.bind (run row27924Orientation.signs 4 0x7321321021a9a2b6)) = box27924_15_gram41_run32 := by decide +kernel

private theorem box27924_15_gram41_run : box27924_15_gram37_right.bind (run row27924Orientation.signs 36 0x7321321021a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a574a793b873b2739273527391732173b753847153413270b897b397b475a38497838173b75343717031) = box27924_15_gram41_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x7321321021a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a574a793b873b2739273527391732173b753847153413270b897b397b475a38497838173b75343717031 box27924_15_gram41_run0_eq (box27924_15_gram41_run32_eq)

def box27924_15_gram41 : Tree 12 := .close 36 0x7321321021a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a574a793b873b2739273527391732173b753847153413270b897b397b475a38497838173b75343717031
private theorem box27924_15_gram41_checked : box27924_15_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram41_run (by decide +kernel)

def box27924_15_gram37 : Tree 12 := .split 4 0x5031534154714371 3 7 (38989976360125) box27924_15_gram38 box27924_15_gram41
private theorem box27924_15_gram37_checked : box27924_15_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram37_run box27924_15_gram37_left_eq box27924_15_gram37_right_eq box27924_15_gram38_checked box27924_15_gram41_checked

private def box27924_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram36_right.bind (run row27924Orientation.signs 10 0x9781917397815341a04140319173817354714371))).map Grid.toRows)
private def box27924_15_gram42_run0 : Option (Grid 12) := box27924_15_gram42_run0Rows.map Grid.ofRows
private theorem box27924_15_gram42_run0_eq : (box27924_15_gram36_right.bind (run row27924Orientation.signs 10 0x9781917397815341a04140319173817354714371)) = box27924_15_gram42_run0 := by decide +kernel

private theorem box27924_15_gram42_run : box27924_15_gram36_right.bind (run row27924Orientation.signs 10 0x9781917397815341a04140319173817354714371) = box27924_15_gram42_run0 :=
  box27924_15_gram42_run0_eq

private def box27924_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram42_run0 0 0 3 7 (38989976360125) false).map Grid.toRows)
private def box27924_15_gram42_left : Option (Grid 12) := box27924_15_gram42_leftRows.map Grid.ofRows
private theorem box27924_15_gram42_left_eq : splitChild? row27924Orientation.signs box27924_15_gram42_run0 0 0 3 7 (38989976360125) false = box27924_15_gram42_left := by decide +kernel

private def box27924_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram42_run0 0 0 3 7 (38989976360125) true).map Grid.toRows)
private def box27924_15_gram42_right : Option (Grid 12) := box27924_15_gram42_rightRows.map Grid.ofRows
private theorem box27924_15_gram42_right_eq : splitChild? row27924Orientation.signs box27924_15_gram42_run0 0 0 3 7 (38989976360125) true = box27924_15_gram42_right := by decide +kernel

private def box27924_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram42_left.bind (run row27924Orientation.signs 32 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584a184a574b8738573b2739273527391735073b7536372a7819781857184718541534140313270b897b397b475a184978391839083847381738073b75343717031))).map Grid.toRows)
private def box27924_15_gram43_run0 : Option (Grid 12) := box27924_15_gram43_run0Rows.map Grid.ofRows
private theorem box27924_15_gram43_run0_eq : (box27924_15_gram42_left.bind (run row27924Orientation.signs 32 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584a184a574b8738573b2739273527391735073b7536372a7819781857184718541534140313270b897b397b475a184978391839083847381738073b75343717031)) = box27924_15_gram43_run0 := by decide +kernel

private def box27924_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram43_run0.bind (run row27924Orientation.signs 32 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584))).map Grid.toRows)
private def box27924_15_gram43_run32 : Option (Grid 12) := box27924_15_gram43_run32Rows.map Grid.ofRows
private theorem box27924_15_gram43_run32_eq : (box27924_15_gram43_run0.bind (run row27924Orientation.signs 32 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584)) = box27924_15_gram43_run32 := by decide +kernel

private def box27924_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram43_run32.bind (run row27924Orientation.signs 11 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3))).map Grid.toRows)
private def box27924_15_gram43_run64 : Option (Grid 12) := box27924_15_gram43_run64Rows.map Grid.ofRows
private theorem box27924_15_gram43_run64_eq : (box27924_15_gram43_run32.bind (run row27924Orientation.signs 11 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3)) = box27924_15_gram43_run64 := by decide +kernel

private theorem box27924_15_gram43_run : box27924_15_gram42_left.bind (run row27924Orientation.signs 75 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584a184a574b8738573b2739273527391735073b7536372a7819781857184718541534140313270b897b397b475a184978391839083847381738073b75343717031) = box27924_15_gram43_run64 :=
  run_from_eq row27924Orientation.signs 32 43 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584a184a574b8738573b2739273527391735073b7536372a7819781857184718541534140313270b897b397b475a184978391839083847381738073b75343717031 box27924_15_gram43_run0_eq (run_from_eq row27924Orientation.signs 32 11 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584 box27924_15_gram43_run32_eq (box27924_15_gram43_run64_eq))

def box27924_15_gram43 : Tree 12 := .close 75 0x92a1a1902190921021a9a2b692b6b2a6ba74a17496b3a793b273b753a25363b2a072a3526352a540b397a2b6b2a6b475ba84a57465b3a793b873b273b753a25365b2a3526352a052a091b897b397a2b6b475ba84a584a184a574b8738573b2739273527391735073b7536372a7819781857184718541534140313270b897b397b475a184978391839083847381738073b75343717031
private theorem box27924_15_gram43_checked : box27924_15_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram43_run (by decide +kernel)

private def box27924_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram42_right.bind (run row27924Orientation.signs 32 0x521021a9a2b6ba74a174a793b273b753a253a3525031b397a2b6b475ba84a584a574a793b8738573b273927352739173b7538571847153413270b8978597b397b475a3849783957384738173b75343717031))).map Grid.toRows)
private def box27924_15_gram44_run0 : Option (Grid 12) := box27924_15_gram44_run0Rows.map Grid.ofRows
private theorem box27924_15_gram44_run0_eq : (box27924_15_gram42_right.bind (run row27924Orientation.signs 32 0x521021a9a2b6ba74a174a793b273b753a253a3525031b397a2b6b475ba84a584a574a793b8738573b273927352739173b7538571847153413270b8978597b397b475a3849783957384738173b75343717031)) = box27924_15_gram44_run0 := by decide +kernel

private def box27924_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram44_run0.bind (run row27924Orientation.signs 9 0x521021a9a2b6ba74a174a793b273b753a253))).map Grid.toRows)
private def box27924_15_gram44_run32 : Option (Grid 12) := box27924_15_gram44_run32Rows.map Grid.ofRows
private theorem box27924_15_gram44_run32_eq : (box27924_15_gram44_run0.bind (run row27924Orientation.signs 9 0x521021a9a2b6ba74a174a793b273b753a253)) = box27924_15_gram44_run32 := by decide +kernel

private theorem box27924_15_gram44_run : box27924_15_gram42_right.bind (run row27924Orientation.signs 41 0x521021a9a2b6ba74a174a793b273b753a253a3525031b397a2b6b475ba84a584a574a793b8738573b273927352739173b7538571847153413270b8978597b397b475a3849783957384738173b75343717031) = box27924_15_gram44_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0x521021a9a2b6ba74a174a793b273b753a253a3525031b397a2b6b475ba84a584a574a793b8738573b273927352739173b7538571847153413270b8978597b397b475a3849783957384738173b75343717031 box27924_15_gram44_run0_eq (box27924_15_gram44_run32_eq)

def box27924_15_gram44 : Tree 12 := .close 41 0x521021a9a2b6ba74a174a793b273b753a253a3525031b397a2b6b475ba84a584a574a793b8738573b273927352739173b7538571847153413270b8978597b397b475a3849783957384738173b75343717031
private theorem box27924_15_gram44_checked : box27924_15_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram44_run (by decide +kernel)

def box27924_15_gram42 : Tree 12 := .split 10 0x9781917397815341a04140319173817354714371 3 7 (38989976360125) box27924_15_gram43 box27924_15_gram44
private theorem box27924_15_gram42_checked : box27924_15_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram42_run box27924_15_gram42_left_eq box27924_15_gram42_right_eq box27924_15_gram43_checked box27924_15_gram44_checked

def box27924_15_gram36 : Tree 12 := .split 6 0x9287437591b39783b173b753 1 7 (-81569979923895) box27924_15_gram37 box27924_15_gram42
private theorem box27924_15_gram36_checked : box27924_15_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram36_run box27924_15_gram36_left_eq box27924_15_gram36_right_eq box27924_15_gram37_checked box27924_15_gram42_checked

private def box27924_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram35_right.bind (run row27924Orientation.signs 6 0x923032708597437597837031))).map Grid.toRows)
private def box27924_15_gram45_run0 : Option (Grid 12) := box27924_15_gram45_run0Rows.map Grid.ofRows
private theorem box27924_15_gram45_run0_eq : (box27924_15_gram35_right.bind (run row27924Orientation.signs 6 0x923032708597437597837031)) = box27924_15_gram45_run0 := by decide +kernel

private theorem box27924_15_gram45_run : box27924_15_gram35_right.bind (run row27924Orientation.signs 6 0x923032708597437597837031) = box27924_15_gram45_run0 :=
  box27924_15_gram45_run0_eq

private def box27924_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram45_run0 0 0 1 7 (-81569979923895) false).map Grid.toRows)
private def box27924_15_gram45_left : Option (Grid 12) := box27924_15_gram45_leftRows.map Grid.ofRows
private theorem box27924_15_gram45_left_eq : splitChild? row27924Orientation.signs box27924_15_gram45_run0 0 0 1 7 (-81569979923895) false = box27924_15_gram45_left := by decide +kernel

private def box27924_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram45_run0 0 0 1 7 (-81569979923895) true).map Grid.toRows)
private def box27924_15_gram45_right : Option (Grid 12) := box27924_15_gram45_rightRows.map Grid.ofRows
private theorem box27924_15_gram45_right_eq : splitChild? row27924Orientation.signs box27924_15_gram45_run0 0 0 1 7 (-81569979923895) true = box27924_15_gram45_right := by decide +kernel

private def box27924_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram45_left.bind (run row27924Orientation.signs 11 0x857184715341a0414031b8978173b753547143718271))).map Grid.toRows)
private def box27924_15_gram46_run0 : Option (Grid 12) := box27924_15_gram46_run0Rows.map Grid.ofRows
private theorem box27924_15_gram46_run0_eq : (box27924_15_gram45_left.bind (run row27924Orientation.signs 11 0x857184715341a0414031b8978173b753547143718271)) = box27924_15_gram46_run0 := by decide +kernel

private theorem box27924_15_gram46_run : box27924_15_gram45_left.bind (run row27924Orientation.signs 11 0x857184715341a0414031b8978173b753547143718271) = box27924_15_gram46_run0 :=
  box27924_15_gram46_run0_eq

private def box27924_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram46_run0 0 0 3 7 (57217185173171) false).map Grid.toRows)
private def box27924_15_gram46_left : Option (Grid 12) := box27924_15_gram46_leftRows.map Grid.ofRows
private theorem box27924_15_gram46_left_eq : splitChild? row27924Orientation.signs box27924_15_gram46_run0 0 0 3 7 (57217185173171) false = box27924_15_gram46_left := by decide +kernel

private def box27924_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram46_run0 0 0 3 7 (57217185173171) true).map Grid.toRows)
private def box27924_15_gram46_right : Option (Grid 12) := box27924_15_gram46_rightRows.map Grid.ofRows
private theorem box27924_15_gram46_right_eq : splitChild? row27924Orientation.signs box27924_15_gram46_run0 0 0 3 7 (57217185173171) true = box27924_15_gram46_right := by decide +kernel

private def box27924_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram46_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba84a174a793b873b273b753a352a281b397a2b6b475ba84a184a574b873b27392738273527391732173b753a781847153413270b397b475a184a79397838173b75343717031))).map Grid.toRows)
private def box27924_15_gram47_run0 : Option (Grid 12) := box27924_15_gram47_run0Rows.map Grid.ofRows
private theorem box27924_15_gram47_run0_eq : (box27924_15_gram46_left.bind (run row27924Orientation.signs 32 0x7321321021a9a2b6ba84a174a793b873b273b753a352a281b397a2b6b475ba84a184a574b873b27392738273527391732173b753a781847153413270b397b475a184a79397838173b75343717031)) = box27924_15_gram47_run0 := by decide +kernel

private def box27924_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram47_run0.bind (run row27924Orientation.signs 7 0x7321321021a9a2b6ba84a174a793))).map Grid.toRows)
private def box27924_15_gram47_run32 : Option (Grid 12) := box27924_15_gram47_run32Rows.map Grid.ofRows
private theorem box27924_15_gram47_run32_eq : (box27924_15_gram47_run0.bind (run row27924Orientation.signs 7 0x7321321021a9a2b6ba84a174a793)) = box27924_15_gram47_run32 := by decide +kernel

private theorem box27924_15_gram47_run : box27924_15_gram46_left.bind (run row27924Orientation.signs 39 0x7321321021a9a2b6ba84a174a793b873b273b753a352a281b397a2b6b475ba84a184a574b873b27392738273527391732173b753a781847153413270b397b475a184a79397838173b75343717031) = box27924_15_gram47_run32 :=
  run_from_eq row27924Orientation.signs 32 7 0x7321321021a9a2b6ba84a174a793b873b273b753a352a281b397a2b6b475ba84a184a574b873b27392738273527391732173b753a781847153413270b397b475a184a79397838173b75343717031 box27924_15_gram47_run0_eq (box27924_15_gram47_run32_eq)

def box27924_15_gram47 : Tree 12 := .close 39 0x7321321021a9a2b6ba84a174a793b873b273b753a352a281b397a2b6b475ba84a184a574b873b27392738273527391732173b753a781847153413270b397b475a184a79397838173b75343717031
private theorem box27924_15_gram47_checked : box27924_15_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram47_run (by decide +kernel)

private def box27924_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram46_right.bind (run row27924Orientation.signs 32 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391a2912190b3975287b475a784a184a084a574a174857392738273917321739073b753a791847153413270b397a1849783917381738073b7535371437132717031))).map Grid.toRows)
private def box27924_15_gram48_run0 : Option (Grid 12) := box27924_15_gram48_run0Rows.map Grid.ofRows
private theorem box27924_15_gram48_run0_eq : (box27924_15_gram46_right.bind (run row27924Orientation.signs 32 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391a2912190b3975287b475a784a184a084a574a174857392738273917321739073b753a791847153413270b397a1849783917381738073b7535371437132717031)) = box27924_15_gram48_run0 := by decide +kernel

private def box27924_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram48_run0.bind (run row27924Orientation.signs 29 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391))).map Grid.toRows)
private def box27924_15_gram48_run32 : Option (Grid 12) := box27924_15_gram48_run32Rows.map Grid.ofRows
private theorem box27924_15_gram48_run32_eq : (box27924_15_gram48_run0.bind (run row27924Orientation.signs 29 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391)) = box27924_15_gram48_run32 := by decide +kernel

private theorem box27924_15_gram48_run : box27924_15_gram46_right.bind (run row27924Orientation.signs 61 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391a2912190b3975287b475a784a184a084a574a174857392738273917321739073b753a791847153413270b397a1849783917381738073b7535371437132717031) = box27924_15_gram48_run32 :=
  run_from_eq row27924Orientation.signs 32 29 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391a2912190b3975287b475a784a184a084a574a174857392738273917321739073b753a791847153413270b397a1849783917381738073b7535371437132717031 box27924_15_gram48_run0_eq (box27924_15_gram48_run32_eq)

def box27924_15_gram48 : Tree 12 := .close 61 0x907390a2a0927092a07292a1a091a281a2b6a174b273ba53b753a352a891a791a391b397a2b6ba84a574a174b873b273ba53b753a891a791a391a2912190b3975287b475a784a184a084a574a174857392738273917321739073b753a791847153413270b397a1849783917381738073b7535371437132717031
private theorem box27924_15_gram48_checked : box27924_15_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram48_run (by decide +kernel)

def box27924_15_gram46 : Tree 12 := .split 11 0x857184715341a0414031b8978173b753547143718271 3 7 (57217185173171) box27924_15_gram47 box27924_15_gram48
private theorem box27924_15_gram46_checked : box27924_15_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram46_run box27924_15_gram46_left_eq box27924_15_gram46_right_eq box27924_15_gram47_checked box27924_15_gram48_checked

private def box27924_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram45_right.bind (run row27924Orientation.signs 5 0x5341b897b75354714371))).map Grid.toRows)
private def box27924_15_gram49_run0 : Option (Grid 12) := box27924_15_gram49_run0Rows.map Grid.ofRows
private theorem box27924_15_gram49_run0_eq : (box27924_15_gram45_right.bind (run row27924Orientation.signs 5 0x5341b897b75354714371)) = box27924_15_gram49_run0 := by decide +kernel

private theorem box27924_15_gram49_run : box27924_15_gram45_right.bind (run row27924Orientation.signs 5 0x5341b897b75354714371) = box27924_15_gram49_run0 :=
  box27924_15_gram49_run0_eq

private def box27924_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram49_run0 0 0 3 7 (57217185173171) false).map Grid.toRows)
private def box27924_15_gram49_left : Option (Grid 12) := box27924_15_gram49_leftRows.map Grid.ofRows
private theorem box27924_15_gram49_left_eq : splitChild? row27924Orientation.signs box27924_15_gram49_run0 0 0 3 7 (57217185173171) false = box27924_15_gram49_left := by decide +kernel

private def box27924_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram49_run0 0 0 3 7 (57217185173171) true).map Grid.toRows)
private def box27924_15_gram49_right : Option (Grid 12) := box27924_15_gram49_rightRows.map Grid.ofRows
private theorem box27924_15_gram49_right_eq : splitChild? row27924Orientation.signs box27924_15_gram49_run0 0 0 3 7 (57217185173171) true = box27924_15_gram49_right := by decide +kernel

private def box27924_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram49_left.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a696a5ba74a574a174a793b273b753a352a291b397a2b6b475ba84a574b8739573b2739273527391732173b753a791847153413270b397b475a184a793978391738173b75343717031))).map Grid.toRows)
private def box27924_15_gram50_run0 : Option (Grid 12) := box27924_15_gram50_run0Rows.map Grid.ofRows
private theorem box27924_15_gram50_run0_eq : (box27924_15_gram49_left.bind (run row27924Orientation.signs 32 0x21a9a2b692b6b2a696a5ba74a574a174a793b273b753a352a291b397a2b6b475ba84a574b8739573b2739273527391732173b753a791847153413270b397b475a184a793978391738173b75343717031)) = box27924_15_gram50_run0 := by decide +kernel

private def box27924_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram50_run0.bind (run row27924Orientation.signs 8 0x21a9a2b692b6b2a696a5ba74a574a174))).map Grid.toRows)
private def box27924_15_gram50_run32 : Option (Grid 12) := box27924_15_gram50_run32Rows.map Grid.ofRows
private theorem box27924_15_gram50_run32_eq : (box27924_15_gram50_run0.bind (run row27924Orientation.signs 8 0x21a9a2b692b6b2a696a5ba74a574a174)) = box27924_15_gram50_run32 := by decide +kernel

private theorem box27924_15_gram50_run : box27924_15_gram49_left.bind (run row27924Orientation.signs 40 0x21a9a2b692b6b2a696a5ba74a574a174a793b273b753a352a291b397a2b6b475ba84a574b8739573b2739273527391732173b753a791847153413270b397b475a184a793978391738173b75343717031) = box27924_15_gram50_run32 :=
  run_from_eq row27924Orientation.signs 32 8 0x21a9a2b692b6b2a696a5ba74a574a174a793b273b753a352a291b397a2b6b475ba84a574b8739573b2739273527391732173b753a791847153413270b397b475a184a793978391738173b75343717031 box27924_15_gram50_run0_eq (box27924_15_gram50_run32_eq)

def box27924_15_gram50 : Tree 12 := .close 40 0x21a9a2b692b6b2a696a5ba74a574a174a793b273b753a352a291b397a2b6b475ba84a574b8739573b2739273527391732173b753a791847153413270b397b475a184a793978391738173b75343717031
private theorem box27924_15_gram50_checked : box27924_15_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram50_run (by decide +kernel)

private def box27924_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram49_right.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352a791a391a291b397a2b6ba84a574a174b873b273b753a791b397b475a784a184957392735273917321739073b753847153413270b39797838173b75343717031))).map Grid.toRows)
private def box27924_15_gram51_run0 : Option (Grid 12) := box27924_15_gram51_run0Rows.map Grid.ofRows
private theorem box27924_15_gram51_run0_eq : (box27924_15_gram49_right.bind (run row27924Orientation.signs 32 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352a791a391a291b397a2b6ba84a574a174b873b273b753a791b397b475a784a184957392735273917321739073b753847153413270b39797838173b75343717031)) = box27924_15_gram51_run0 := by decide +kernel

private def box27924_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram51_run0.bind (run row27924Orientation.signs 23 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352))).map Grid.toRows)
private def box27924_15_gram51_run32 : Option (Grid 12) := box27924_15_gram51_run32Rows.map Grid.ofRows
private theorem box27924_15_gram51_run32_eq : (box27924_15_gram51_run0.bind (run row27924Orientation.signs 23 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352)) = box27924_15_gram51_run32 := by decide +kernel

private theorem box27924_15_gram51_run : box27924_15_gram49_right.bind (run row27924Orientation.signs 55 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352a791a391a291b397a2b6ba84a574a174b873b273b753a791b397b475a784a184957392735273917321739073b753847153413270b39797838173b75343717031) = box27924_15_gram51_run32 :=
  run_from_eq row27924Orientation.signs 32 23 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352a791a391a291b397a2b6ba84a574a174b873b273b753a791b397b475a784a184957392735273917321739073b753847153413270b39797838173b75343717031 box27924_15_gram51_run0_eq (box27924_15_gram51_run32_eq)

def box27924_15_gram51 : Tree 12 := .close 55 0x21a9a2b692a5a574a174a793b273ba53b753a352a3912190b397a2b692b6b2a696a5a574a174b273ba53b753a352a791a391a291b397a2b6ba84a574a174b873b273b753a791b397b475a784a184957392735273917321739073b753847153413270b39797838173b75343717031
private theorem box27924_15_gram51_checked : box27924_15_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram51_run (by decide +kernel)

def box27924_15_gram49 : Tree 12 := .split 5 0x5341b897b75354714371 3 7 (57217185173171) box27924_15_gram50 box27924_15_gram51
private theorem box27924_15_gram49_checked : box27924_15_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram49_run box27924_15_gram49_left_eq box27924_15_gram49_right_eq box27924_15_gram50_checked box27924_15_gram51_checked

def box27924_15_gram45 : Tree 12 := .split 6 0x923032708597437597837031 1 7 (-81569979923895) box27924_15_gram46 box27924_15_gram49
private theorem box27924_15_gram45_checked : box27924_15_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram45_run box27924_15_gram45_left_eq box27924_15_gram45_right_eq box27924_15_gram46_checked box27924_15_gram49_checked

def box27924_15_gram35 : Tree 12 := .split 1 0x5471 3 7 (48103580766648) box27924_15_gram36 box27924_15_gram45
theorem box27924_15_gram35_checked : box27924_15_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram35_run box27924_15_gram35_left_eq box27924_15_gram35_right_eq box27924_15_gram36_checked box27924_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
