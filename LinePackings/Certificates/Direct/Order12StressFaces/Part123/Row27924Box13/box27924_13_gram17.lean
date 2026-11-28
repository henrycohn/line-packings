module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

/-! # Gram checks for row 27924 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27924_13_gram17_run : box27924_13_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_13_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_13_gram16_left

private def box27924_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram16_left 0 0 1 7 (-91543320796241) false).map Grid.toRows)
private def box27924_13_gram17_left : Option (Grid 12) := box27924_13_gram17_leftRows.map Grid.ofRows
private theorem box27924_13_gram17_left_eq : splitChild? row27924Orientation.signs box27924_13_gram16_left 0 0 1 7 (-91543320796241) false = box27924_13_gram17_left := by decide +kernel

private def box27924_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram16_left 0 0 1 7 (-91543320796241) true).map Grid.toRows)
private def box27924_13_gram17_right : Option (Grid 12) := box27924_13_gram17_rightRows.map Grid.ofRows
private theorem box27924_13_gram17_right_eq : splitChild? row27924Orientation.signs box27924_13_gram16_left 0 0 1 7 (-91543320796241) true = box27924_13_gram17_right := by decide +kernel

private def box27924_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram17_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_13_gram18_run0 : Option (Grid 12) := box27924_13_gram18_run0Rows.map Grid.ofRows
private theorem box27924_13_gram18_run0_eq : (box27924_13_gram17_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_13_gram18_run0 := by decide +kernel

private theorem box27924_13_gram18_run : box27924_13_gram17_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_13_gram18_run0 :=
  box27924_13_gram18_run0_eq

private def box27924_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram18_run0 0 0 3 7 (46203866741767) false).map Grid.toRows)
private def box27924_13_gram18_left : Option (Grid 12) := box27924_13_gram18_leftRows.map Grid.ofRows
private theorem box27924_13_gram18_left_eq : splitChild? row27924Orientation.signs box27924_13_gram18_run0 0 0 3 7 (46203866741767) false = box27924_13_gram18_left := by decide +kernel

private def box27924_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram18_run0 0 0 3 7 (46203866741767) true).map Grid.toRows)
private def box27924_13_gram18_right : Option (Grid 12) := box27924_13_gram18_rightRows.map Grid.ofRows
private theorem box27924_13_gram18_right_eq : splitChild? row27924Orientation.signs box27924_13_gram18_run0 0 0 3 7 (46203866741767) true = box27924_13_gram18_right := by decide +kernel

private def box27924_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371))).map Grid.toRows)
private def box27924_13_gram19_run0 : Option (Grid 12) := box27924_13_gram19_run0Rows.map Grid.ofRows
private theorem box27924_13_gram19_run0_eq : (box27924_13_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371)) = box27924_13_gram19_run0 := by decide +kernel

private theorem box27924_13_gram19_run : box27924_13_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371) = box27924_13_gram19_run0 :=
  box27924_13_gram19_run0_eq

private def box27924_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram19_run0 0 0 1 7 (-102186825578560) false).map Grid.toRows)
private def box27924_13_gram19_left : Option (Grid 12) := box27924_13_gram19_leftRows.map Grid.ofRows
private theorem box27924_13_gram19_left_eq : splitChild? row27924Orientation.signs box27924_13_gram19_run0 0 0 1 7 (-102186825578560) false = box27924_13_gram19_left := by decide +kernel

private def box27924_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram19_run0 0 0 1 7 (-102186825578560) true).map Grid.toRows)
private def box27924_13_gram19_right : Option (Grid 12) := box27924_13_gram19_rightRows.map Grid.ofRows
private theorem box27924_13_gram19_right_eq : splitChild? row27924Orientation.signs box27924_13_gram19_run0 0 0 1 7 (-102186825578560) true = box27924_13_gram19_right := by decide +kernel

private def box27924_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27924_13_gram20_run0 : Option (Grid 12) := box27924_13_gram20_run0Rows.map Grid.ofRows
private theorem box27924_13_gram20_run0_eq : (box27924_13_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371)) = box27924_13_gram20_run0 := by decide +kernel

private theorem box27924_13_gram20_run : box27924_13_gram19_left.bind (run row27924Orientation.signs 3 0x534154714371) = box27924_13_gram20_run0 :=
  box27924_13_gram20_run0_eq

private def box27924_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram20_run0 0 0 3 7 (36943079422047) false).map Grid.toRows)
private def box27924_13_gram20_left : Option (Grid 12) := box27924_13_gram20_leftRows.map Grid.ofRows
private theorem box27924_13_gram20_left_eq : splitChild? row27924Orientation.signs box27924_13_gram20_run0 0 0 3 7 (36943079422047) false = box27924_13_gram20_left := by decide +kernel

private def box27924_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram20_run0 0 0 3 7 (36943079422047) true).map Grid.toRows)
private def box27924_13_gram20_right : Option (Grid 12) := box27924_13_gram20_rightRows.map Grid.ofRows
private theorem box27924_13_gram20_right_eq : splitChild? row27924Orientation.signs box27924_13_gram20_run0 0 0 3 7 (36943079422047) true = box27924_13_gram20_right := by decide +kernel

private def box27924_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram20_left.bind (run row27924Orientation.signs 32 0x321021a932a5a574a174a793a592a392a35292a1a2919541a5b9a2b6ba84b8739573b2739273527391732173b75394313270b397b475a184978384738173b75343717031))).map Grid.toRows)
private def box27924_13_gram21_run0 : Option (Grid 12) := box27924_13_gram21_run0Rows.map Grid.ofRows
private theorem box27924_13_gram21_run0_eq : (box27924_13_gram20_left.bind (run row27924Orientation.signs 32 0x321021a932a5a574a174a793a592a392a35292a1a2919541a5b9a2b6ba84b8739573b2739273527391732173b75394313270b397b475a184978384738173b75343717031)) = box27924_13_gram21_run0 := by decide +kernel

private def box27924_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram21_run0.bind (run row27924Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box27924_13_gram21_run32 : Option (Grid 12) := box27924_13_gram21_run32Rows.map Grid.ofRows
private theorem box27924_13_gram21_run32_eq : (box27924_13_gram21_run0.bind (run row27924Orientation.signs 2 0x321021a9)) = box27924_13_gram21_run32 := by decide +kernel

private theorem box27924_13_gram21_run : box27924_13_gram20_left.bind (run row27924Orientation.signs 34 0x321021a932a5a574a174a793a592a392a35292a1a2919541a5b9a2b6ba84b8739573b2739273527391732173b75394313270b397b475a184978384738173b75343717031) = box27924_13_gram21_run32 :=
  run_from_eq row27924Orientation.signs 32 2 0x321021a932a5a574a174a793a592a392a35292a1a2919541a5b9a2b6ba84b8739573b2739273527391732173b75394313270b397b475a184978384738173b75343717031 box27924_13_gram21_run0_eq (box27924_13_gram21_run32_eq)

def box27924_13_gram21 : Tree 12 := .close 34 0x321021a932a5a574a174a793a592a392a35292a1a2919541a5b9a2b6ba84b8739573b2739273527391732173b75394313270b397b475a184978384738173b75343717031
private theorem box27924_13_gram21_checked : box27924_13_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram21_run (by decide +kernel)

private def box27924_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram20_right.bind (run row27924Orientation.signs 24 0x321021a9a2b6ba84a184b873b2739273917381732173b753b453ba4332708130b897b397b47597838073b75332717031))).map Grid.toRows)
private def box27924_13_gram22_run0 : Option (Grid 12) := box27924_13_gram22_run0Rows.map Grid.ofRows
private theorem box27924_13_gram22_run0_eq : (box27924_13_gram20_right.bind (run row27924Orientation.signs 24 0x321021a9a2b6ba84a184b873b2739273917381732173b753b453ba4332708130b897b397b47597838073b75332717031)) = box27924_13_gram22_run0 := by decide +kernel

private theorem box27924_13_gram22_run : box27924_13_gram20_right.bind (run row27924Orientation.signs 24 0x321021a9a2b6ba84a184b873b2739273917381732173b753b453ba4332708130b897b397b47597838073b75332717031) = box27924_13_gram22_run0 :=
  box27924_13_gram22_run0_eq

def box27924_13_gram22 : Tree 12 := .close 24 0x321021a9a2b6ba84a184b873b2739273917381732173b753b453ba4332708130b897b397b47597838073b75332717031
private theorem box27924_13_gram22_checked : box27924_13_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram22_run (by decide +kernel)

def box27924_13_gram20 : Tree 12 := .split 3 0x534154714371 3 7 (36943079422047) box27924_13_gram21 box27924_13_gram22
private theorem box27924_13_gram20_checked : box27924_13_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram20_run box27924_13_gram20_left_eq box27924_13_gram20_right_eq box27924_13_gram21_checked box27924_13_gram22_checked

private def box27924_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram19_right.bind (run row27924Orientation.signs 6 0x5341a0414031547143717031))).map Grid.toRows)
private def box27924_13_gram23_run0 : Option (Grid 12) := box27924_13_gram23_run0Rows.map Grid.ofRows
private theorem box27924_13_gram23_run0_eq : (box27924_13_gram19_right.bind (run row27924Orientation.signs 6 0x5341a0414031547143717031)) = box27924_13_gram23_run0 := by decide +kernel

private theorem box27924_13_gram23_run : box27924_13_gram19_right.bind (run row27924Orientation.signs 6 0x5341a0414031547143717031) = box27924_13_gram23_run0 :=
  box27924_13_gram23_run0_eq

private def box27924_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram23_run0 0 0 3 7 (36943079422047) false).map Grid.toRows)
private def box27924_13_gram23_left : Option (Grid 12) := box27924_13_gram23_leftRows.map Grid.ofRows
private theorem box27924_13_gram23_left_eq : splitChild? row27924Orientation.signs box27924_13_gram23_run0 0 0 3 7 (36943079422047) false = box27924_13_gram23_left := by decide +kernel

private def box27924_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram23_run0 0 0 3 7 (36943079422047) true).map Grid.toRows)
private def box27924_13_gram23_right : Option (Grid 12) := box27924_13_gram23_rightRows.map Grid.ofRows
private theorem box27924_13_gram23_right_eq : splitChild? row27924Orientation.signs box27924_13_gram23_run0 0 0 3 7 (36943079422047) true = box27924_13_gram23_right := by decide +kernel

private def box27924_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram23_left.bind (run row27924Orientation.signs 32 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a35292a1a2919541b397a2b6ba84a584b873b2739273527391732173b7538571b451a54194313270b397b475b175a184978390838573847381738073b75343717031))).map Grid.toRows)
private def box27924_13_gram24_run0 : Option (Grid 12) := box27924_13_gram24_run0Rows.map Grid.ofRows
private theorem box27924_13_gram24_run0_eq : (box27924_13_gram23_left.bind (run row27924Orientation.signs 32 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a35292a1a2919541b397a2b6ba84a584b873b2739273527391732173b7538571b451a54194313270b397b475b175a184978390838573847381738073b75343717031)) = box27924_13_gram24_run0 := by decide +kernel

private def box27924_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram24_run0.bind (run row27924Orientation.signs 17 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a352))).map Grid.toRows)
private def box27924_13_gram24_run32 : Option (Grid 12) := box27924_13_gram24_run32Rows.map Grid.ofRows
private theorem box27924_13_gram24_run32_eq : (box27924_13_gram24_run0.bind (run row27924Orientation.signs 17 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a352)) = box27924_13_gram24_run32 := by decide +kernel

private theorem box27924_13_gram24_run : box27924_13_gram23_left.bind (run row27924Orientation.signs 49 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a35292a1a2919541b397a2b6ba84a584b873b2739273527391732173b7538571b451a54194313270b397b475b175a184978390838573847381738073b75343717031) = box27924_13_gram24_run32 :=
  run_from_eq row27924Orientation.signs 32 17 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a35292a1a2919541b397a2b6ba84a584b873b2739273527391732173b7538571b451a54194313270b397b475b175a184978390838573847381738073b75343717031 box27924_13_gram24_run0_eq (box27924_13_gram24_run32_eq)

def box27924_13_gram24 : Tree 12 := .close 49 0x90a2a072907292a1a091219021a9a2b6a174a793b273ba53b753a592a392a192a35292a1a2919541b397a2b6ba84a584b873b2739273527391732173b7538571b451a54194313270b397b475b175a184978390838573847381738073b75343717031
private theorem box27924_13_gram24_checked : box27924_13_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram24_run (by decide +kernel)

private def box27924_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram23_right.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84a184b873b273927391732173b753b453a2818471b45153413270b897b397a184978381732173b753437170313270))).map Grid.toRows)
private def box27924_13_gram25_run0 : Option (Grid 12) := box27924_13_gram25_run0Rows.map Grid.ofRows
private theorem box27924_13_gram25_run0_eq : (box27924_13_gram23_right.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84a184b873b273927391732173b753b453a2818471b45153413270b897b397a184978381732173b753437170313270)) = box27924_13_gram25_run0 := by decide +kernel

private theorem box27924_13_gram25_run : box27924_13_gram23_right.bind (run row27924Orientation.signs 26 0x21a9a2b6ba84a184b873b273927391732173b753b453a2818471b45153413270b897b397a184978381732173b753437170313270) = box27924_13_gram25_run0 :=
  box27924_13_gram25_run0_eq

def box27924_13_gram25 : Tree 12 := .close 26 0x21a9a2b6ba84a184b873b273927391732173b753b453a2818471b45153413270b897b397a184978381732173b753437170313270
private theorem box27924_13_gram25_checked : box27924_13_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram25_run (by decide +kernel)

def box27924_13_gram23 : Tree 12 := .split 6 0x5341a0414031547143717031 3 7 (36943079422047) box27924_13_gram24 box27924_13_gram25
private theorem box27924_13_gram23_checked : box27924_13_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram23_run box27924_13_gram23_left_eq box27924_13_gram23_right_eq box27924_13_gram24_checked box27924_13_gram25_checked

def box27924_13_gram19 : Tree 12 := .split 7 0x9287437591b39783b173b7535371 1 7 (-102186825578560) box27924_13_gram20 box27924_13_gram23
private theorem box27924_13_gram19_checked : box27924_13_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram19_run box27924_13_gram19_left_eq box27924_13_gram19_right_eq box27924_13_gram20_checked box27924_13_gram23_checked

private def box27924_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram18_right.bind (run row27924Orientation.signs 8 0x3210b8979287437591759783b7535371))).map Grid.toRows)
private def box27924_13_gram26_run0 : Option (Grid 12) := box27924_13_gram26_run0Rows.map Grid.ofRows
private theorem box27924_13_gram26_run0_eq : (box27924_13_gram18_right.bind (run row27924Orientation.signs 8 0x3210b8979287437591759783b7535371)) = box27924_13_gram26_run0 := by decide +kernel

private theorem box27924_13_gram26_run : box27924_13_gram18_right.bind (run row27924Orientation.signs 8 0x3210b8979287437591759783b7535371) = box27924_13_gram26_run0 :=
  box27924_13_gram26_run0_eq

private def box27924_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram26_run0 0 0 1 7 (-102186825578560) false).map Grid.toRows)
private def box27924_13_gram26_left : Option (Grid 12) := box27924_13_gram26_leftRows.map Grid.ofRows
private theorem box27924_13_gram26_left_eq : splitChild? row27924Orientation.signs box27924_13_gram26_run0 0 0 1 7 (-102186825578560) false = box27924_13_gram26_left := by decide +kernel

private def box27924_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram26_run0 0 0 1 7 (-102186825578560) true).map Grid.toRows)
private def box27924_13_gram26_right : Option (Grid 12) := box27924_13_gram26_rightRows.map Grid.ofRows
private theorem box27924_13_gram26_right_eq : splitChild? row27924Orientation.signs box27924_13_gram26_run0 0 0 1 7 (-102186825578560) true = box27924_13_gram26_right := by decide +kernel

private def box27924_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram26_left.bind (run row27924Orientation.signs 32 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a18465b365b2635263203210b397528781758573b2738273b753b253605221303210b397859395735073b75353412130321091732173907354714371827132717031))).map Grid.toRows)
private def box27924_13_gram27_run0 : Option (Grid 12) := box27924_13_gram27_run0Rows.map Grid.ofRows
private theorem box27924_13_gram27_run0_eq : (box27924_13_gram26_left.bind (run row27924Orientation.signs 32 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a18465b365b2635263203210b397528781758573b2738273b753b253605221303210b397859395735073b75353412130321091732173907354714371827132717031)) = box27924_13_gram27_run0 := by decide +kernel

private def box27924_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram27_run0.bind (run row27924Orientation.signs 32 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a184))).map Grid.toRows)
private def box27924_13_gram27_run32 : Option (Grid 12) := box27924_13_gram27_run32Rows.map Grid.ofRows
private theorem box27924_13_gram27_run32_eq : (box27924_13_gram27_run0.bind (run row27924Orientation.signs 32 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a184)) = box27924_13_gram27_run32 := by decide +kernel

private def box27924_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram27_run32.bind (run row27924Orientation.signs 14 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b9))).map Grid.toRows)
private def box27924_13_gram27_run64 : Option (Grid 12) := box27924_13_gram27_run64Rows.map Grid.ofRows
private theorem box27924_13_gram27_run64_eq : (box27924_13_gram27_run32.bind (run row27924Orientation.signs 14 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b9)) = box27924_13_gram27_run64 := by decide +kernel

private theorem box27924_13_gram27_run : box27924_13_gram26_left.bind (run row27924Orientation.signs 78 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a18465b365b2635263203210b397528781758573b2738273b753b253605221303210b397859395735073b75353412130321091732173907354714371827132717031) = box27924_13_gram27_run64 :=
  run_from_eq row27924Orientation.signs 32 46 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a18465b365b2635263203210b397528781758573b2738273b753b253605221303210b397859395735073b75353412130321091732173907354714371827132717031 box27924_13_gram27_run0_eq (run_from_eq row27924Orientation.signs 32 14 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a184 box27924_13_gram27_run32_eq (box27924_13_gram27_run64_eq))

def box27924_13_gram27 : Tree 12 := .close 78 0xa174a793a192a365a265a5849273a562a541a18665b38621321086b961a89652865263526152a2918621219086b992b6b26565b3b87392738273b753b2539652635261523210b39765b396739273b7537653635265b363522130a18465b365b2635263203210b397528781758573b2738273b753b253605221303210b397859395735073b75353412130321091732173907354714371827132717031
private theorem box27924_13_gram27_checked : box27924_13_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram27_run (by decide +kernel)

private def box27924_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram26_right.bind (run row27924Orientation.signs 8 0x84715341a04140318173547143717031))).map Grid.toRows)
private def box27924_13_gram28_run0 : Option (Grid 12) := box27924_13_gram28_run0Rows.map Grid.ofRows
private theorem box27924_13_gram28_run0_eq : (box27924_13_gram26_right.bind (run row27924Orientation.signs 8 0x84715341a04140318173547143717031)) = box27924_13_gram28_run0 := by decide +kernel

private theorem box27924_13_gram28_run : box27924_13_gram26_right.bind (run row27924Orientation.signs 8 0x84715341a04140318173547143717031) = box27924_13_gram28_run0 :=
  box27924_13_gram28_run0_eq

private def box27924_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram28_run0 0 0 3 7 (55464654061487) false).map Grid.toRows)
private def box27924_13_gram28_left : Option (Grid 12) := box27924_13_gram28_leftRows.map Grid.ofRows
private theorem box27924_13_gram28_left_eq : splitChild? row27924Orientation.signs box27924_13_gram28_run0 0 0 3 7 (55464654061487) false = box27924_13_gram28_left := by decide +kernel

private def box27924_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram28_run0 0 0 3 7 (55464654061487) true).map Grid.toRows)
private def box27924_13_gram28_right : Option (Grid 12) := box27924_13_gram28_rightRows.map Grid.ofRows
private theorem box27924_13_gram28_right_eq : splitChild? row27924Orientation.signs box27924_13_gram28_run0 0 0 3 7 (55464654061487) true = box27924_13_gram28_right := by decide +kernel

private def box27924_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram28_left.bind (run row27924Orientation.signs 24 0x21a8a2b6ba84a174b873b27382732173b753b453a7918471b45153413270b397b197a184978391738173b75343717031))).map Grid.toRows)
private def box27924_13_gram29_run0 : Option (Grid 12) := box27924_13_gram29_run0Rows.map Grid.ofRows
private theorem box27924_13_gram29_run0_eq : (box27924_13_gram28_left.bind (run row27924Orientation.signs 24 0x21a8a2b6ba84a174b873b27382732173b753b453a7918471b45153413270b397b197a184978391738173b75343717031)) = box27924_13_gram29_run0 := by decide +kernel

private theorem box27924_13_gram29_run : box27924_13_gram28_left.bind (run row27924Orientation.signs 24 0x21a8a2b6ba84a174b873b27382732173b753b453a7918471b45153413270b397b197a184978391738173b75343717031) = box27924_13_gram29_run0 :=
  box27924_13_gram29_run0_eq

def box27924_13_gram29 : Tree 12 := .close 24 0x21a8a2b6ba84a174b873b27382732173b753b453a7918471b45153413270b397b197a184978391738173b75343717031
private theorem box27924_13_gram29_checked : box27924_13_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram29_run (by decide +kernel)

private def box27924_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram28_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a174b873b27392739173b753a7918471ba9032702130b397b475a184a084978391738173b0738073b753327170313270))).map Grid.toRows)
private def box27924_13_gram30_run0 : Option (Grid 12) := box27924_13_gram30_run0Rows.map Grid.ofRows
private theorem box27924_13_gram30_run0_eq : (box27924_13_gram28_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a174b873b27392739173b753a7918471ba9032702130b397b475a184a084978391738173b0738073b753327170313270)) = box27924_13_gram30_run0 := by decide +kernel

private theorem box27924_13_gram30_run : box27924_13_gram28_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a174b873b27392739173b753a7918471ba9032702130b397b475a184a084978391738173b0738073b753327170313270) = box27924_13_gram30_run0 :=
  box27924_13_gram30_run0_eq

def box27924_13_gram30 : Tree 12 := .close 27 0x21a9a2b6ba84a174b873b27392739173b753a7918471ba9032702130b397b475a184a084978391738173b0738073b753327170313270
private theorem box27924_13_gram30_checked : box27924_13_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram30_run (by decide +kernel)

def box27924_13_gram28 : Tree 12 := .split 8 0x84715341a04140318173547143717031 3 7 (55464654061487) box27924_13_gram29 box27924_13_gram30
private theorem box27924_13_gram28_checked : box27924_13_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram28_run box27924_13_gram28_left_eq box27924_13_gram28_right_eq box27924_13_gram29_checked box27924_13_gram30_checked

def box27924_13_gram26 : Tree 12 := .split 8 0x3210b8979287437591759783b7535371 1 7 (-102186825578560) box27924_13_gram27 box27924_13_gram28
private theorem box27924_13_gram26_checked : box27924_13_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram26_run box27924_13_gram26_left_eq box27924_13_gram26_right_eq box27924_13_gram27_checked box27924_13_gram28_checked

def box27924_13_gram18 : Tree 12 := .split 1 0x5471 3 7 (46203866741767) box27924_13_gram19 box27924_13_gram26
private theorem box27924_13_gram18_checked : box27924_13_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram18_run box27924_13_gram18_left_eq box27924_13_gram18_right_eq box27924_13_gram19_checked box27924_13_gram26_checked

private def box27924_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram17_right.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_13_gram31_run0 : Option (Grid 12) := box27924_13_gram31_run0Rows.map Grid.ofRows
private theorem box27924_13_gram31_run0_eq : (box27924_13_gram17_right.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_13_gram31_run0 := by decide +kernel

private theorem box27924_13_gram31_run : box27924_13_gram17_right.bind (run row27924Orientation.signs 2 0x43755471) = box27924_13_gram31_run0 :=
  box27924_13_gram31_run0_eq

private def box27924_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram31_run0 0 0 3 7 (46203866741767) false).map Grid.toRows)
private def box27924_13_gram31_left : Option (Grid 12) := box27924_13_gram31_leftRows.map Grid.ofRows
private theorem box27924_13_gram31_left_eq : splitChild? row27924Orientation.signs box27924_13_gram31_run0 0 0 3 7 (46203866741767) false = box27924_13_gram31_left := by decide +kernel

private def box27924_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram31_run0 0 0 3 7 (46203866741767) true).map Grid.toRows)
private def box27924_13_gram31_right : Option (Grid 12) := box27924_13_gram31_rightRows.map Grid.ofRows
private theorem box27924_13_gram31_right_eq : splitChild? row27924Orientation.signs box27924_13_gram31_run0 0 0 3 7 (46203866741767) true = box27924_13_gram31_right := by decide +kernel

private def box27924_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram31_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753))).map Grid.toRows)
private def box27924_13_gram32_run0 : Option (Grid 12) := box27924_13_gram32_run0Rows.map Grid.ofRows
private theorem box27924_13_gram32_run0_eq : (box27924_13_gram31_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753)) = box27924_13_gram32_run0 := by decide +kernel

private theorem box27924_13_gram32_run : box27924_13_gram31_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753) = box27924_13_gram32_run0 :=
  box27924_13_gram32_run0_eq

private def box27924_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram32_run0 0 0 1 7 (-80899816013922) false).map Grid.toRows)
private def box27924_13_gram32_left : Option (Grid 12) := box27924_13_gram32_leftRows.map Grid.ofRows
private theorem box27924_13_gram32_left_eq : splitChild? row27924Orientation.signs box27924_13_gram32_run0 0 0 1 7 (-80899816013922) false = box27924_13_gram32_left := by decide +kernel

private def box27924_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram32_run0 0 0 1 7 (-80899816013922) true).map Grid.toRows)
private def box27924_13_gram32_right : Option (Grid 12) := box27924_13_gram32_rightRows.map Grid.ofRows
private theorem box27924_13_gram32_right_eq : splitChild? row27924Orientation.signs box27924_13_gram32_run0 0 0 1 7 (-80899816013922) true = box27924_13_gram32_right := by decide +kernel

private def box27924_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram32_left.bind (run row27924Orientation.signs 8 0x97815341a04140319173547143717031))).map Grid.toRows)
private def box27924_13_gram33_run0 : Option (Grid 12) := box27924_13_gram33_run0Rows.map Grid.ofRows
private theorem box27924_13_gram33_run0_eq : (box27924_13_gram32_left.bind (run row27924Orientation.signs 8 0x97815341a04140319173547143717031)) = box27924_13_gram33_run0 := by decide +kernel

private theorem box27924_13_gram33_run : box27924_13_gram32_left.bind (run row27924Orientation.signs 8 0x97815341a04140319173547143717031) = box27924_13_gram33_run0 :=
  box27924_13_gram33_run0_eq

private def box27924_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram33_run0 0 0 3 7 (36943079422047) false).map Grid.toRows)
private def box27924_13_gram33_left : Option (Grid 12) := box27924_13_gram33_leftRows.map Grid.ofRows
private theorem box27924_13_gram33_left_eq : splitChild? row27924Orientation.signs box27924_13_gram33_run0 0 0 3 7 (36943079422047) false = box27924_13_gram33_left := by decide +kernel

private def box27924_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram33_run0 0 0 3 7 (36943079422047) true).map Grid.toRows)
private def box27924_13_gram33_right : Option (Grid 12) := box27924_13_gram33_rightRows.map Grid.ofRows
private theorem box27924_13_gram33_right_eq : splitChild? row27924Orientation.signs box27924_13_gram33_run0 0 0 3 7 (36943079422047) true = box27924_13_gram33_right := by decide +kernel

private def box27924_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram33_left.bind (run row27924Orientation.signs 32 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897b397a2b6b475ba84a584a574a793b873b27392735273b17391732173b753a78197813270b397b475a384a1849783857384739173817390735073b75343717031))).map Grid.toRows)
private def box27924_13_gram34_run0 : Option (Grid 12) := box27924_13_gram34_run0Rows.map Grid.ofRows
private theorem box27924_13_gram34_run0_eq : (box27924_13_gram33_left.bind (run row27924Orientation.signs 32 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897b397a2b6b475ba84a584a574a793b873b27392735273b17391732173b753a78197813270b397b475a384a1849783857384739173817390735073b75343717031)) = box27924_13_gram34_run0 := by decide +kernel

private def box27924_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram34_run0.bind (run row27924Orientation.signs 32 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897))).map Grid.toRows)
private def box27924_13_gram34_run32 : Option (Grid 12) := box27924_13_gram34_run32Rows.map Grid.ofRows
private theorem box27924_13_gram34_run32_eq : (box27924_13_gram34_run0.bind (run row27924Orientation.signs 32 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897)) = box27924_13_gram34_run32 := by decide +kernel

private theorem box27924_13_gram34_run : box27924_13_gram33_left.bind (run row27924Orientation.signs 64 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897b397a2b6b475ba84a584a574a793b873b27392735273b17391732173b753a78197813270b397b475a384a1849783857384739173817390735073b75343717031) = box27924_13_gram34_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897b397a2b6b475ba84a584a574a793b873b27392735273b17391732173b753a78197813270b397b475a384a1849783857384739173817390735073b75343717031 box27924_13_gram34_run0_eq (box27924_13_gram34_run32_eq)

def box27924_13_gram34 : Tree 12 := .close 64 0x321032a921a9a2b6a174a793b273ba53b753a592a35292a1a540b397a2b6ba84a174a793b8739573b2739273b753a192a072a352a791a291a0919781b451b897b397a2b6b475ba84a584a574a793b873b27392735273b17391732173b753a78197813270b397b475a384a1849783857384739173817390735073b75343717031
private theorem box27924_13_gram34_checked : box27924_13_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram34_run (by decide +kernel)

private def box27924_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram33_right.bind (run row27924Orientation.signs 32 0x90a2a092a072907292a1a291a091921021a9a2b6ba84a184a084b873b273927391732173b753a2818471b45153413270b897b397b197b475978390838273b1739173817321738073b7535371437170313270))).map Grid.toRows)
private def box27924_13_gram35_run0 : Option (Grid 12) := box27924_13_gram35_run0Rows.map Grid.ofRows
private theorem box27924_13_gram35_run0_eq : (box27924_13_gram33_right.bind (run row27924Orientation.signs 32 0x90a2a092a072907292a1a291a091921021a9a2b6ba84a184a084b873b273927391732173b753a2818471b45153413270b897b397b197b475978390838273b1739173817321738073b7535371437170313270)) = box27924_13_gram35_run0 := by decide +kernel

private def box27924_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram35_run0.bind (run row27924Orientation.signs 9 0x90a2a092a072907292a1a291a091921021a9))).map Grid.toRows)
private def box27924_13_gram35_run32 : Option (Grid 12) := box27924_13_gram35_run32Rows.map Grid.ofRows
private theorem box27924_13_gram35_run32_eq : (box27924_13_gram35_run0.bind (run row27924Orientation.signs 9 0x90a2a092a072907292a1a291a091921021a9)) = box27924_13_gram35_run32 := by decide +kernel

private theorem box27924_13_gram35_run : box27924_13_gram33_right.bind (run row27924Orientation.signs 41 0x90a2a092a072907292a1a291a091921021a9a2b6ba84a184a084b873b273927391732173b753a2818471b45153413270b897b397b197b475978390838273b1739173817321738073b7535371437170313270) = box27924_13_gram35_run32 :=
  run_from_eq row27924Orientation.signs 32 9 0x90a2a092a072907292a1a291a091921021a9a2b6ba84a184a084b873b273927391732173b753a2818471b45153413270b897b397b197b475978390838273b1739173817321738073b7535371437170313270 box27924_13_gram35_run0_eq (box27924_13_gram35_run32_eq)

def box27924_13_gram35 : Tree 12 := .close 41 0x90a2a092a072907292a1a291a091921021a9a2b6ba84a184a084b873b273927391732173b753a2818471b45153413270b897b397b197b475978390838273b1739173817321738073b7535371437170313270
private theorem box27924_13_gram35_checked : box27924_13_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram35_run (by decide +kernel)

def box27924_13_gram33 : Tree 12 := .split 8 0x97815341a04140319173547143717031 3 7 (36943079422047) box27924_13_gram34 box27924_13_gram35
private theorem box27924_13_gram33_checked : box27924_13_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram33_run box27924_13_gram33_left_eq box27924_13_gram33_right_eq box27924_13_gram34_checked box27924_13_gram35_checked

private def box27924_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram32_right.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b7539781b3979173b75397815341a04140319173817354714371))).map Grid.toRows)
private def box27924_13_gram36_run0 : Option (Grid 12) := box27924_13_gram36_run0Rows.map Grid.ofRows
private theorem box27924_13_gram36_run0_eq : (box27924_13_gram32_right.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b7539781b3979173b75397815341a04140319173817354714371)) = box27924_13_gram36_run0 := by decide +kernel

private theorem box27924_13_gram36_run : box27924_13_gram32_right.bind (run row27924Orientation.signs 18 0xb397b753b397b753b397b7539781b3979173b75397815341a04140319173817354714371) = box27924_13_gram36_run0 :=
  box27924_13_gram36_run0_eq

private def box27924_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram36_run0 0 0 3 7 (36943079422047) false).map Grid.toRows)
private def box27924_13_gram36_left : Option (Grid 12) := box27924_13_gram36_leftRows.map Grid.ofRows
private theorem box27924_13_gram36_left_eq : splitChild? row27924Orientation.signs box27924_13_gram36_run0 0 0 3 7 (36943079422047) false = box27924_13_gram36_left := by decide +kernel

private def box27924_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram36_run0 0 0 3 7 (36943079422047) true).map Grid.toRows)
private def box27924_13_gram36_right : Option (Grid 12) := box27924_13_gram36_rightRows.map Grid.ofRows
private theorem box27924_13_gram36_right_eq : splitChild? row27924Orientation.signs box27924_13_gram36_run0 0 0 3 7 (36943079422047) true = box27924_13_gram36_right := by decide +kernel

private def box27924_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram36_left.bind (run row27924Orientation.signs 32 0x90a490a2a07292a1a291a09194712190921021a9a2b6ba84a184a793b873b27392739173b75397818471534140313270b897b397b475a38497839183908381738073b75343717031))).map Grid.toRows)
private def box27924_13_gram37_run0 : Option (Grid 12) := box27924_13_gram37_run0Rows.map Grid.ofRows
private theorem box27924_13_gram37_run0_eq : (box27924_13_gram36_left.bind (run row27924Orientation.signs 32 0x90a490a2a07292a1a291a09194712190921021a9a2b6ba84a184a793b873b27392739173b75397818471534140313270b897b397b475a38497839183908381738073b75343717031)) = box27924_13_gram37_run0 := by decide +kernel

private def box27924_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram37_run0.bind (run row27924Orientation.signs 4 0x90a490a2a07292a1))).map Grid.toRows)
private def box27924_13_gram37_run32 : Option (Grid 12) := box27924_13_gram37_run32Rows.map Grid.ofRows
private theorem box27924_13_gram37_run32_eq : (box27924_13_gram37_run0.bind (run row27924Orientation.signs 4 0x90a490a2a07292a1)) = box27924_13_gram37_run32 := by decide +kernel

private theorem box27924_13_gram37_run : box27924_13_gram36_left.bind (run row27924Orientation.signs 36 0x90a490a2a07292a1a291a09194712190921021a9a2b6ba84a184a793b873b27392739173b75397818471534140313270b897b397b475a38497839183908381738073b75343717031) = box27924_13_gram37_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x90a490a2a07292a1a291a09194712190921021a9a2b6ba84a184a793b873b27392739173b75397818471534140313270b897b397b475a38497839183908381738073b75343717031 box27924_13_gram37_run0_eq (box27924_13_gram37_run32_eq)

def box27924_13_gram37 : Tree 12 := .close 36 0x90a490a2a07292a1a291a09194712190921021a9a2b6ba84a184a793b873b27392739173b75397818471534140313270b897b397b475a38497839183908381738073b75343717031
private theorem box27924_13_gram37_checked : box27924_13_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram37_run (by decide +kernel)

private def box27924_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram36_right.bind (run row27924Orientation.signs 31 0x90a4a072a791a291a0919471a2b6ba84a184a084a793b873b273927391732173b7538471534140313270b897b397b475a384978381738073b75343717031))).map Grid.toRows)
private def box27924_13_gram38_run0 : Option (Grid 12) := box27924_13_gram38_run0Rows.map Grid.ofRows
private theorem box27924_13_gram38_run0_eq : (box27924_13_gram36_right.bind (run row27924Orientation.signs 31 0x90a4a072a791a291a0919471a2b6ba84a184a084a793b873b273927391732173b7538471534140313270b897b397b475a384978381738073b75343717031)) = box27924_13_gram38_run0 := by decide +kernel

private theorem box27924_13_gram38_run : box27924_13_gram36_right.bind (run row27924Orientation.signs 31 0x90a4a072a791a291a0919471a2b6ba84a184a084a793b873b273927391732173b7538471534140313270b897b397b475a384978381738073b75343717031) = box27924_13_gram38_run0 :=
  box27924_13_gram38_run0_eq

def box27924_13_gram38 : Tree 12 := .close 31 0x90a4a072a791a291a0919471a2b6ba84a184a084a793b873b273927391732173b7538471534140313270b897b397b475a384978381738073b75343717031
private theorem box27924_13_gram38_checked : box27924_13_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram38_run (by decide +kernel)

def box27924_13_gram36 : Tree 12 := .split 18 0xb397b753b397b753b397b7539781b3979173b75397815341a04140319173817354714371 3 7 (36943079422047) box27924_13_gram37 box27924_13_gram38
private theorem box27924_13_gram36_checked : box27924_13_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram36_run box27924_13_gram36_left_eq box27924_13_gram36_right_eq box27924_13_gram37_checked box27924_13_gram38_checked

def box27924_13_gram32 : Tree 12 := .split 5 0x928791b39783b173b753 1 7 (-80899816013922) box27924_13_gram33 box27924_13_gram36
private theorem box27924_13_gram32_checked : box27924_13_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram32_run box27924_13_gram32_left_eq box27924_13_gram32_right_eq box27924_13_gram33_checked box27924_13_gram36_checked

private def box27924_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram31_right.bind (run row27924Orientation.signs 5 0x92838273327097837031))).map Grid.toRows)
private def box27924_13_gram39_run0 : Option (Grid 12) := box27924_13_gram39_run0Rows.map Grid.ofRows
private theorem box27924_13_gram39_run0_eq : (box27924_13_gram31_right.bind (run row27924Orientation.signs 5 0x92838273327097837031)) = box27924_13_gram39_run0 := by decide +kernel

private theorem box27924_13_gram39_run : box27924_13_gram31_right.bind (run row27924Orientation.signs 5 0x92838273327097837031) = box27924_13_gram39_run0 :=
  box27924_13_gram39_run0_eq

private def box27924_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram39_run0 0 0 1 7 (-80899816013922) false).map Grid.toRows)
private def box27924_13_gram39_left : Option (Grid 12) := box27924_13_gram39_leftRows.map Grid.ofRows
private theorem box27924_13_gram39_left_eq : splitChild? row27924Orientation.signs box27924_13_gram39_run0 0 0 1 7 (-80899816013922) false = box27924_13_gram39_left := by decide +kernel

private def box27924_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram39_run0 0 0 1 7 (-80899816013922) true).map Grid.toRows)
private def box27924_13_gram39_right : Option (Grid 12) := box27924_13_gram39_rightRows.map Grid.ofRows
private theorem box27924_13_gram39_right_eq : splitChild? row27924Orientation.signs box27924_13_gram39_run0 0 0 1 7 (-80899816013922) true = box27924_13_gram39_right := by decide +kernel

private def box27924_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram39_left.bind (run row27924Orientation.signs 6 0x84715341b897817354714371))).map Grid.toRows)
private def box27924_13_gram40_run0 : Option (Grid 12) := box27924_13_gram40_run0Rows.map Grid.ofRows
private theorem box27924_13_gram40_run0_eq : (box27924_13_gram39_left.bind (run row27924Orientation.signs 6 0x84715341b897817354714371)) = box27924_13_gram40_run0 := by decide +kernel

private theorem box27924_13_gram40_run : box27924_13_gram39_left.bind (run row27924Orientation.signs 6 0x84715341b897817354714371) = box27924_13_gram40_run0 :=
  box27924_13_gram40_run0_eq

private def box27924_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram40_run0 0 0 3 7 (55464654061487) false).map Grid.toRows)
private def box27924_13_gram40_left : Option (Grid 12) := box27924_13_gram40_leftRows.map Grid.ofRows
private theorem box27924_13_gram40_left_eq : splitChild? row27924Orientation.signs box27924_13_gram40_run0 0 0 3 7 (55464654061487) false = box27924_13_gram40_left := by decide +kernel

private def box27924_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram40_run0 0 0 3 7 (55464654061487) true).map Grid.toRows)
private def box27924_13_gram40_right : Option (Grid 12) := box27924_13_gram40_rightRows.map Grid.ofRows
private theorem box27924_13_gram40_right_eq : splitChild? row27924Orientation.signs box27924_13_gram40_run0 0 0 3 7 (55464654061487) true = box27924_13_gram40_right := by decide +kernel

private def box27924_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram40_left.bind (run row27924Orientation.signs 28 0x21a9a2b6ba84a174b873b273927391732173b753a791a2918471534192703270b397b475a184978390839173817321738073b75343717031))).map Grid.toRows)
private def box27924_13_gram41_run0 : Option (Grid 12) := box27924_13_gram41_run0Rows.map Grid.ofRows
private theorem box27924_13_gram41_run0_eq : (box27924_13_gram40_left.bind (run row27924Orientation.signs 28 0x21a9a2b6ba84a174b873b273927391732173b753a791a2918471534192703270b397b475a184978390839173817321738073b75343717031)) = box27924_13_gram41_run0 := by decide +kernel

private theorem box27924_13_gram41_run : box27924_13_gram40_left.bind (run row27924Orientation.signs 28 0x21a9a2b6ba84a174b873b273927391732173b753a791a2918471534192703270b397b475a184978390839173817321738073b75343717031) = box27924_13_gram41_run0 :=
  box27924_13_gram41_run0_eq

def box27924_13_gram41 : Tree 12 := .close 28 0x21a9a2b6ba84a174b873b273927391732173b753a791a2918471534192703270b397b475a184978390839173817321738073b75343717031
private theorem box27924_13_gram41_checked : box27924_13_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram41_run (by decide +kernel)

private def box27924_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b273b753a891a791a281b397b475a184927391732173b7538471534132709783817343717031))).map Grid.toRows)
private def box27924_13_gram42_run0 : Option (Grid 12) := box27924_13_gram42_run0Rows.map Grid.ofRows
private theorem box27924_13_gram42_run0_eq : (box27924_13_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b273b753a891a791a281b397b475a184927391732173b7538471534132709783817343717031)) = box27924_13_gram42_run0 := by decide +kernel

private theorem box27924_13_gram42_run : box27924_13_gram40_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a174b873b273b753a891a791a281b397b475a184927391732173b7538471534132709783817343717031) = box27924_13_gram42_run0 :=
  box27924_13_gram42_run0_eq

def box27924_13_gram42 : Tree 12 := .close 24 0x21a9a2b6ba84a174b873b273b753a891a791a281b397b475a184927391732173b7538471534132709783817343717031
private theorem box27924_13_gram42_checked : box27924_13_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram42_run (by decide +kernel)

def box27924_13_gram40 : Tree 12 := .split 6 0x84715341b897817354714371 3 7 (55464654061487) box27924_13_gram41 box27924_13_gram42
private theorem box27924_13_gram40_checked : box27924_13_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram40_run box27924_13_gram40_left_eq box27924_13_gram40_right_eq box27924_13_gram41_checked box27924_13_gram42_checked

private def box27924_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram39_right.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173547143717031))).map Grid.toRows)
private def box27924_13_gram43_run0 : Option (Grid 12) := box27924_13_gram43_run0Rows.map Grid.ofRows
private theorem box27924_13_gram43_run0_eq : (box27924_13_gram39_right.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173547143717031)) = box27924_13_gram43_run0 := by decide +kernel

private theorem box27924_13_gram43_run : box27924_13_gram39_right.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173547143717031) = box27924_13_gram43_run0 :=
  box27924_13_gram43_run0_eq

private def box27924_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram43_run0 0 0 3 7 (55464654061487) false).map Grid.toRows)
private def box27924_13_gram43_left : Option (Grid 12) := box27924_13_gram43_leftRows.map Grid.ofRows
private theorem box27924_13_gram43_left_eq : splitChild? row27924Orientation.signs box27924_13_gram43_run0 0 0 3 7 (55464654061487) false = box27924_13_gram43_left := by decide +kernel

private def box27924_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram43_run0 0 0 3 7 (55464654061487) true).map Grid.toRows)
private def box27924_13_gram43_right : Option (Grid 12) := box27924_13_gram43_rightRows.map Grid.ofRows
private theorem box27924_13_gram43_right_eq : splitChild? row27924Orientation.signs box27924_13_gram43_run0 0 0 3 7 (55464654061487) true = box27924_13_gram43_right := by decide +kernel

private def box27924_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram43_left.bind (run row27924Orientation.signs 32 0x90a2a092a07292a1a291a091921021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783908382739173817321738073b753437170313270))).map Grid.toRows)
private def box27924_13_gram44_run0 : Option (Grid 12) := box27924_13_gram44_run0Rows.map Grid.ofRows
private theorem box27924_13_gram44_run0_eq : (box27924_13_gram43_left.bind (run row27924Orientation.signs 32 0x90a2a092a07292a1a291a091921021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783908382739173817321738073b753437170313270)) = box27924_13_gram44_run0 := by decide +kernel

private def box27924_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram44_run0.bind (run row27924Orientation.signs 4 0x90a2a092a07292a1))).map Grid.toRows)
private def box27924_13_gram44_run32 : Option (Grid 12) := box27924_13_gram44_run32Rows.map Grid.ofRows
private theorem box27924_13_gram44_run32_eq : (box27924_13_gram44_run0.bind (run row27924Orientation.signs 4 0x90a2a092a07292a1)) = box27924_13_gram44_run32 := by decide +kernel

private theorem box27924_13_gram44_run : box27924_13_gram43_left.bind (run row27924Orientation.signs 36 0x90a2a092a07292a1a291a091921021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783908382739173817321738073b753437170313270) = box27924_13_gram44_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x90a2a092a07292a1a291a091921021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783908382739173817321738073b753437170313270 box27924_13_gram44_run0_eq (box27924_13_gram44_run32_eq)

def box27924_13_gram44 : Tree 12 := .close 36 0x90a2a092a07292a1a291a091921021a9a2b6ba84a174b873b273927391732173b753a791a281847153413270b397b475a1849783908382739173817321738073b753437170313270
private theorem box27924_13_gram44_checked : box27924_13_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram44_run (by decide +kernel)

private def box27924_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram43_right.bind (run row27924Orientation.signs 32 0x32b7b2a6ba74a274a793b753a352a391a2914271b397a2b6b475ba84a574a174b873b273927391732173b7534253a791847153413270b397b475a1849783527391738173b753437170313270))).map Grid.toRows)
private def box27924_13_gram45_run0 : Option (Grid 12) := box27924_13_gram45_run0Rows.map Grid.ofRows
private theorem box27924_13_gram45_run0_eq : (box27924_13_gram43_right.bind (run row27924Orientation.signs 32 0x32b7b2a6ba74a274a793b753a352a391a2914271b397a2b6b475ba84a574a174b873b273927391732173b7534253a791847153413270b397b475a1849783527391738173b753437170313270)) = box27924_13_gram45_run0 := by decide +kernel

private def box27924_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram45_run0.bind (run row27924Orientation.signs 6 0x32b7b2a6ba74a274a793b753))).map Grid.toRows)
private def box27924_13_gram45_run32 : Option (Grid 12) := box27924_13_gram45_run32Rows.map Grid.ofRows
private theorem box27924_13_gram45_run32_eq : (box27924_13_gram45_run0.bind (run row27924Orientation.signs 6 0x32b7b2a6ba74a274a793b753)) = box27924_13_gram45_run32 := by decide +kernel

private theorem box27924_13_gram45_run : box27924_13_gram43_right.bind (run row27924Orientation.signs 38 0x32b7b2a6ba74a274a793b753a352a391a2914271b397a2b6b475ba84a574a174b873b273927391732173b7534253a791847153413270b397b475a1849783527391738173b753437170313270) = box27924_13_gram45_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x32b7b2a6ba74a274a793b753a352a391a2914271b397a2b6b475ba84a574a174b873b273927391732173b7534253a791847153413270b397b475a1849783527391738173b753437170313270 box27924_13_gram45_run0_eq (box27924_13_gram45_run32_eq)

def box27924_13_gram45 : Tree 12 := .close 38 0x32b7b2a6ba74a274a793b753a352a391a2914271b397a2b6b475ba84a574a174b873b273927391732173b7534253a791847153413270b397b475a1849783527391738173b753437170313270
private theorem box27924_13_gram45_checked : box27924_13_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram45_run (by decide +kernel)

def box27924_13_gram43 : Tree 12 := .split 9 0x84715341a0414031b8978173547143717031 3 7 (55464654061487) box27924_13_gram44 box27924_13_gram45
private theorem box27924_13_gram43_checked : box27924_13_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram43_run box27924_13_gram43_left_eq box27924_13_gram43_right_eq box27924_13_gram44_checked box27924_13_gram45_checked

def box27924_13_gram39 : Tree 12 := .split 5 0x92838273327097837031 1 7 (-80899816013922) box27924_13_gram40 box27924_13_gram43
private theorem box27924_13_gram39_checked : box27924_13_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram39_run box27924_13_gram39_left_eq box27924_13_gram39_right_eq box27924_13_gram40_checked box27924_13_gram43_checked

def box27924_13_gram31 : Tree 12 := .split 2 0x43755471 3 7 (46203866741767) box27924_13_gram32 box27924_13_gram39
private theorem box27924_13_gram31_checked : box27924_13_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram31_run box27924_13_gram31_left_eq box27924_13_gram31_right_eq box27924_13_gram32_checked box27924_13_gram39_checked

def box27924_13_gram17 : Tree 12 := .split 0 0x0 1 7 (-91543320796241) box27924_13_gram18 box27924_13_gram31
theorem box27924_13_gram17_checked : box27924_13_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram17_run box27924_13_gram17_left_eq box27924_13_gram17_right_eq box27924_13_gram18_checked box27924_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
