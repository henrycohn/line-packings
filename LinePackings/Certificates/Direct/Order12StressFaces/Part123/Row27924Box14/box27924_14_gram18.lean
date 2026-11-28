module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram17_left.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_14_gram18_run0 : Option (Grid 12) := box27924_14_gram18_run0Rows.map Grid.ofRows
private theorem box27924_14_gram18_run0_eq : (box27924_14_gram17_left.bind (run row27924Orientation.signs 1 0x5471)) = box27924_14_gram18_run0 := by decide +kernel

private theorem box27924_14_gram18_run : box27924_14_gram17_left.bind (run row27924Orientation.signs 1 0x5471) = box27924_14_gram18_run0 :=
  box27924_14_gram18_run0_eq

private def box27924_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram18_run0 0 0 3 7 (47153308326108) false).map Grid.toRows)
private def box27924_14_gram18_left : Option (Grid 12) := box27924_14_gram18_leftRows.map Grid.ofRows
private theorem box27924_14_gram18_left_eq : splitChild? row27924Orientation.signs box27924_14_gram18_run0 0 0 3 7 (47153308326108) false = box27924_14_gram18_left := by decide +kernel

private def box27924_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram18_run0 0 0 3 7 (47153308326108) true).map Grid.toRows)
private def box27924_14_gram18_right : Option (Grid 12) := box27924_14_gram18_rightRows.map Grid.ofRows
private theorem box27924_14_gram18_right_eq : splitChild? row27924Orientation.signs box27924_14_gram18_run0 0 0 3 7 (47153308326108) true = box27924_14_gram18_right := by decide +kernel

private def box27924_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371))).map Grid.toRows)
private def box27924_14_gram19_run0 : Option (Grid 12) := box27924_14_gram19_run0Rows.map Grid.ofRows
private theorem box27924_14_gram19_run0_eq : (box27924_14_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371)) = box27924_14_gram19_run0 := by decide +kernel

private theorem box27924_14_gram19_run : box27924_14_gram18_left.bind (run row27924Orientation.signs 7 0x9287437591b39783b173b7535371) = box27924_14_gram19_run0 :=
  box27924_14_gram19_run0_eq

private def box27924_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram19_run0 0 0 1 7 (-102218815325383) false).map Grid.toRows)
private def box27924_14_gram19_left : Option (Grid 12) := box27924_14_gram19_leftRows.map Grid.ofRows
private theorem box27924_14_gram19_left_eq : splitChild? row27924Orientation.signs box27924_14_gram19_run0 0 0 1 7 (-102218815325383) false = box27924_14_gram19_left := by decide +kernel

private def box27924_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram19_run0 0 0 1 7 (-102218815325383) true).map Grid.toRows)
private def box27924_14_gram19_right : Option (Grid 12) := box27924_14_gram19_rightRows.map Grid.ofRows
private theorem box27924_14_gram19_right_eq : splitChild? row27924Orientation.signs box27924_14_gram19_run0 0 0 1 7 (-102218815325383) true = box27924_14_gram19_right := by decide +kernel

private def box27924_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram19_left.bind (run row27924Orientation.signs 5 0x53415471437132717031))).map Grid.toRows)
private def box27924_14_gram20_run0 : Option (Grid 12) := box27924_14_gram20_run0Rows.map Grid.ofRows
private theorem box27924_14_gram20_run0_eq : (box27924_14_gram19_left.bind (run row27924Orientation.signs 5 0x53415471437132717031)) = box27924_14_gram20_run0 := by decide +kernel

private theorem box27924_14_gram20_run : box27924_14_gram19_left.bind (run row27924Orientation.signs 5 0x53415471437132717031) = box27924_14_gram20_run0 :=
  box27924_14_gram20_run0_eq

private def box27924_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram20_run0 0 0 3 7 (37965835292409) false).map Grid.toRows)
private def box27924_14_gram20_left : Option (Grid 12) := box27924_14_gram20_leftRows.map Grid.ofRows
private theorem box27924_14_gram20_left_eq : splitChild? row27924Orientation.signs box27924_14_gram20_run0 0 0 3 7 (37965835292409) false = box27924_14_gram20_left := by decide +kernel

private def box27924_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram20_run0 0 0 3 7 (37965835292409) true).map Grid.toRows)
private def box27924_14_gram20_right : Option (Grid 12) := box27924_14_gram20_rightRows.map Grid.ofRows
private theorem box27924_14_gram20_right_eq : splitChild? row27924Orientation.signs box27924_14_gram20_run0 0 0 3 7 (37965835292409) true = box27924_14_gram20_right := by decide +kernel

private def box27924_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram20_left.bind (run row27924Orientation.signs 32 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753b451a5415341a04140313270b397b475b175a384a18497839083847381738073b75343717031))).map Grid.toRows)
private def box27924_14_gram21_run0 : Option (Grid 12) := box27924_14_gram21_run0Rows.map Grid.ofRows
private theorem box27924_14_gram21_run0_eq : (box27924_14_gram20_left.bind (run row27924Orientation.signs 32 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753b451a5415341a04140313270b397b475b175a384a18497839083847381738073b75343717031)) = box27924_14_gram21_run0 := by decide +kernel

private def box27924_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram21_run0.bind (run row27924Orientation.signs 32 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6))).map Grid.toRows)
private def box27924_14_gram21_run32 : Option (Grid 12) := box27924_14_gram21_run32Rows.map Grid.ofRows
private theorem box27924_14_gram21_run32_eq : (box27924_14_gram21_run0.bind (run row27924Orientation.signs 32 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6)) = box27924_14_gram21_run32 := by decide +kernel

private def box27924_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram21_run32.bind (run row27924Orientation.signs 19 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740))).map Grid.toRows)
private def box27924_14_gram21_run64 : Option (Grid 12) := box27924_14_gram21_run64Rows.map Grid.ofRows
private theorem box27924_14_gram21_run64_eq : (box27924_14_gram21_run32.bind (run row27924Orientation.signs 19 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740)) = box27924_14_gram21_run64 := by decide +kernel

private theorem box27924_14_gram21_run : box27924_14_gram20_left.bind (run row27924Orientation.signs 83 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753b451a5415341a04140313270b397b475b175a384a18497839083847381738073b75343717031) = box27924_14_gram21_run64 :=
  run_from_eq row27924Orientation.signs 32 51 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753b451a5415341a04140313270b397b475b175a384a18497839083847381738073b75343717031 box27924_14_gram21_run0_eq (run_from_eq row27924Orientation.signs 32 19 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6 box27924_14_gram21_run32_eq (box27924_14_gram21_run64_eq))

def box27924_14_gram21 : Tree 12 := .close 83 0x21a882a7a2b6a174a893a7938293b273ba53a592a392a192ba6292a1a291a541a1902190a740a2b632a5a174a793b273ba53b753a592a072a35292a1a2919541a740a540b397a2b6ba84a174a793b873b273b753a192a072a352a0919471b451a7b9b397a2b6b475b175ba84a084a793b873b27392735273917321735073b753b451a5415341a04140313270b397b475b175a384a18497839083847381738073b75343717031
private theorem box27924_14_gram21_checked : box27924_14_gram21.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram21_run (by decide +kernel)

private def box27924_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram20_right.bind (run row27924Orientation.signs 28 0x3271321021a9a2b6ba84a184b873b273927391738173b753b453ba435341327081302130b897b397b47597838073b7534371327170313270))).map Grid.toRows)
private def box27924_14_gram22_run0 : Option (Grid 12) := box27924_14_gram22_run0Rows.map Grid.ofRows
private theorem box27924_14_gram22_run0_eq : (box27924_14_gram20_right.bind (run row27924Orientation.signs 28 0x3271321021a9a2b6ba84a184b873b273927391738173b753b453ba435341327081302130b897b397b47597838073b7534371327170313270)) = box27924_14_gram22_run0 := by decide +kernel

private theorem box27924_14_gram22_run : box27924_14_gram20_right.bind (run row27924Orientation.signs 28 0x3271321021a9a2b6ba84a184b873b273927391738173b753b453ba435341327081302130b897b397b47597838073b7534371327170313270) = box27924_14_gram22_run0 :=
  box27924_14_gram22_run0_eq

def box27924_14_gram22 : Tree 12 := .close 28 0x3271321021a9a2b6ba84a184b873b273927391738173b753b453ba435341327081302130b897b397b47597838073b7534371327170313270
private theorem box27924_14_gram22_checked : box27924_14_gram22.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram22_run (by decide +kernel)

def box27924_14_gram20 : Tree 12 := .split 5 0x53415471437132717031 3 7 (37965835292409) box27924_14_gram21 box27924_14_gram22
private theorem box27924_14_gram20_checked : box27924_14_gram20.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram20_run box27924_14_gram20_left_eq box27924_14_gram20_right_eq box27924_14_gram21_checked box27924_14_gram22_checked

private def box27924_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram19_right.bind (run row27924Orientation.signs 5 0x5341a041403154714371))).map Grid.toRows)
private def box27924_14_gram23_run0 : Option (Grid 12) := box27924_14_gram23_run0Rows.map Grid.ofRows
private theorem box27924_14_gram23_run0_eq : (box27924_14_gram19_right.bind (run row27924Orientation.signs 5 0x5341a041403154714371)) = box27924_14_gram23_run0 := by decide +kernel

private theorem box27924_14_gram23_run : box27924_14_gram19_right.bind (run row27924Orientation.signs 5 0x5341a041403154714371) = box27924_14_gram23_run0 :=
  box27924_14_gram23_run0_eq

private def box27924_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram23_run0 0 0 3 7 (37965835292409) false).map Grid.toRows)
private def box27924_14_gram23_left : Option (Grid 12) := box27924_14_gram23_leftRows.map Grid.ofRows
private theorem box27924_14_gram23_left_eq : splitChild? row27924Orientation.signs box27924_14_gram23_run0 0 0 3 7 (37965835292409) false = box27924_14_gram23_left := by decide +kernel

private def box27924_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram23_run0 0 0 3 7 (37965835292409) true).map Grid.toRows)
private def box27924_14_gram23_right : Option (Grid 12) := box27924_14_gram23_rightRows.map Grid.ofRows
private theorem box27924_14_gram23_right_eq : splitChild? row27924Orientation.signs box27924_14_gram23_run0 0 0 3 7 (37965835292409) true = box27924_14_gram23_right := by decide +kernel

private def box27924_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram23_left.bind (run row27924Orientation.signs 32 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451b397a2b6b475b175ba84a793b873b2739273527391732173b753b451a54140313270a540b397b475b175a384a184a08497839083847380735073b75343717031))).map Grid.toRows)
private def box27924_14_gram24_run0 : Option (Grid 12) := box27924_14_gram24_run0Rows.map Grid.ofRows
private theorem box27924_14_gram24_run0_eq : (box27924_14_gram23_left.bind (run row27924Orientation.signs 32 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451b397a2b6b475b175ba84a793b873b2739273527391732173b753b451a54140313270a540b397b475b175a384a184a08497839083847380735073b75343717031)) = box27924_14_gram24_run0 := by decide +kernel

private def box27924_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram24_run0.bind (run row27924Orientation.signs 32 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451))).map Grid.toRows)
private def box27924_14_gram24_run32 : Option (Grid 12) := box27924_14_gram24_run32Rows.map Grid.ofRows
private theorem box27924_14_gram24_run32_eq : (box27924_14_gram24_run0.bind (run row27924Orientation.signs 32 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451)) = box27924_14_gram24_run32 := by decide +kernel

private def box27924_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram24_run32.bind (run row27924Orientation.signs 30 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190))).map Grid.toRows)
private def box27924_14_gram24_run64 : Option (Grid 12) := box27924_14_gram24_run64Rows.map Grid.ofRows
private theorem box27924_14_gram24_run64_eq : (box27924_14_gram24_run32.bind (run row27924Orientation.signs 30 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190)) = box27924_14_gram24_run64 := by decide +kernel

private theorem box27924_14_gram24_run : box27924_14_gram23_left.bind (run row27924Orientation.signs 94 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451b397a2b6b475b175ba84a793b873b2739273527391732173b753b451a54140313270a540b397b475b175a384a184a08497839083847380735073b75343717031) = box27924_14_gram24_run64 :=
  run_from_eq row27924Orientation.signs 32 62 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451b397a2b6b475b175ba84a793b873b2739273527391732173b753b451a54140313270a540b397b475b175a384a184a08497839083847380735073b75343717031 box27924_14_gram24_run0_eq (run_from_eq row27924Orientation.signs 32 30 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451 box27924_14_gram24_run32_eq (box27924_14_gram24_run64_eq))

def box27924_14_gram24 : Tree 12 := .close 94 0xa074a793a3927092a07292a1a2914091a74194a0a1902190a2b6a174a793b2739173ba53b753a592a072a35292a1a291a0919741954194a0a1902190a740a540b397a2b6ba84a174a793b873b273b753a072a35292a1b451a740a540b397a2b6b475b175ba84a793b873b273b753a192a072a352a291a0919471b451b397a2b6b475b175ba84a793b873b2739273527391732173b753b451a54140313270a540b397b475b175a384a184a08497839083847380735073b75343717031
private theorem box27924_14_gram24_checked : box27924_14_gram24.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram24_run (by decide +kernel)

private def box27924_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram23_right.bind (run row27924Orientation.signs 23 0x7321321021a9a2b6ba84a184b873b273927391732173b753b45384713270b897b397b47597838173b75343717031))).map Grid.toRows)
private def box27924_14_gram25_run0 : Option (Grid 12) := box27924_14_gram25_run0Rows.map Grid.ofRows
private theorem box27924_14_gram25_run0_eq : (box27924_14_gram23_right.bind (run row27924Orientation.signs 23 0x7321321021a9a2b6ba84a184b873b273927391732173b753b45384713270b897b397b47597838173b75343717031)) = box27924_14_gram25_run0 := by decide +kernel

private theorem box27924_14_gram25_run : box27924_14_gram23_right.bind (run row27924Orientation.signs 23 0x7321321021a9a2b6ba84a184b873b273927391732173b753b45384713270b897b397b47597838173b75343717031) = box27924_14_gram25_run0 :=
  box27924_14_gram25_run0_eq

def box27924_14_gram25 : Tree 12 := .close 23 0x7321321021a9a2b6ba84a184b873b273927391732173b753b45384713270b897b397b47597838173b75343717031
private theorem box27924_14_gram25_checked : box27924_14_gram25.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram25_run (by decide +kernel)

def box27924_14_gram23 : Tree 12 := .split 5 0x5341a041403154714371 3 7 (37965835292409) box27924_14_gram24 box27924_14_gram25
private theorem box27924_14_gram23_checked : box27924_14_gram23.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram23_run box27924_14_gram23_left_eq box27924_14_gram23_right_eq box27924_14_gram24_checked box27924_14_gram25_checked

def box27924_14_gram19 : Tree 12 := .split 7 0x9287437591b39783b173b7535371 1 7 (-102218815325383) box27924_14_gram20 box27924_14_gram23
private theorem box27924_14_gram19_checked : box27924_14_gram19.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram19_run box27924_14_gram19_left_eq box27924_14_gram19_right_eq box27924_14_gram20_checked box27924_14_gram23_checked

private def box27924_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram18_right.bind (run row27924Orientation.signs 6 0x213092874375978353713271))).map Grid.toRows)
private def box27924_14_gram26_run0 : Option (Grid 12) := box27924_14_gram26_run0Rows.map Grid.ofRows
private theorem box27924_14_gram26_run0_eq : (box27924_14_gram18_right.bind (run row27924Orientation.signs 6 0x213092874375978353713271)) = box27924_14_gram26_run0 := by decide +kernel

private theorem box27924_14_gram26_run : box27924_14_gram18_right.bind (run row27924Orientation.signs 6 0x213092874375978353713271) = box27924_14_gram26_run0 :=
  box27924_14_gram26_run0_eq

private def box27924_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram26_run0 0 0 1 7 (-102218815325383) false).map Grid.toRows)
private def box27924_14_gram26_left : Option (Grid 12) := box27924_14_gram26_leftRows.map Grid.ofRows
private theorem box27924_14_gram26_left_eq : splitChild? row27924Orientation.signs box27924_14_gram26_run0 0 0 1 7 (-102218815325383) false = box27924_14_gram26_left := by decide +kernel

private def box27924_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram26_run0 0 0 1 7 (-102218815325383) true).map Grid.toRows)
private def box27924_14_gram26_right : Option (Grid 12) := box27924_14_gram26_rightRows.map Grid.ofRows
private theorem box27924_14_gram26_right_eq : splitChild? row27924Orientation.signs box27924_14_gram26_run0 0 0 1 7 (-102218815325383) true = box27924_14_gram26_right := by decide +kernel

private def box27924_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram26_left.bind (run row27924Orientation.signs 32 0x65b36352615265b36352b39765b38273b7538672213063203210b3978273b75365b276526352605221303210b397528781758573b2738273b753b25321303210b397859395735073b75353412130321054714371827132717031))).map Grid.toRows)
private def box27924_14_gram27_run0 : Option (Grid 12) := box27924_14_gram27_run0Rows.map Grid.ofRows
private theorem box27924_14_gram27_run0_eq : (box27924_14_gram26_left.bind (run row27924Orientation.signs 32 0x65b36352615265b36352b39765b38273b7538672213063203210b3978273b75365b276526352605221303210b397528781758573b2738273b753b25321303210b397859395735073b75353412130321054714371827132717031)) = box27924_14_gram27_run0 := by decide +kernel

private def box27924_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram27_run0.bind (run row27924Orientation.signs 13 0x65b36352615265b36352b39765b38273b7538672213063203210))).map Grid.toRows)
private def box27924_14_gram27_run32 : Option (Grid 12) := box27924_14_gram27_run32Rows.map Grid.ofRows
private theorem box27924_14_gram27_run32_eq : (box27924_14_gram27_run0.bind (run row27924Orientation.signs 13 0x65b36352615265b36352b39765b38273b7538672213063203210)) = box27924_14_gram27_run32 := by decide +kernel

private theorem box27924_14_gram27_run : box27924_14_gram26_left.bind (run row27924Orientation.signs 45 0x65b36352615265b36352b39765b38273b7538672213063203210b3978273b75365b276526352605221303210b397528781758573b2738273b753b25321303210b397859395735073b75353412130321054714371827132717031) = box27924_14_gram27_run32 :=
  run_from_eq row27924Orientation.signs 32 13 0x65b36352615265b36352b39765b38273b7538672213063203210b3978273b75365b276526352605221303210b397528781758573b2738273b753b25321303210b397859395735073b75353412130321054714371827132717031 box27924_14_gram27_run0_eq (box27924_14_gram27_run32_eq)

private def box27924_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram27_run32 0 0 3 7 (56340781359807) false).map Grid.toRows)
private def box27924_14_gram27_left : Option (Grid 12) := box27924_14_gram27_leftRows.map Grid.ofRows
private theorem box27924_14_gram27_left_eq : splitChild? row27924Orientation.signs box27924_14_gram27_run32 0 0 3 7 (56340781359807) false = box27924_14_gram27_left := by decide +kernel

private def box27924_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram27_run32 0 0 3 7 (56340781359807) true).map Grid.toRows)
private def box27924_14_gram27_right : Option (Grid 12) := box27924_14_gram27_rightRows.map Grid.ofRows
private theorem box27924_14_gram27_right_eq : splitChild? row27924Orientation.signs box27924_14_gram27_run32 0 0 3 7 (56340781359807) true = box27924_14_gram27_right := by decide +kernel

private def box27924_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram27_left.bind (run row27924Orientation.signs 26 0xa295a2659265a58465b3957385739273a56296526352a2818471a5415341b3975287a18465b39783857392738173b75363524371))).map Grid.toRows)
private def box27924_14_gram28_run0 : Option (Grid 12) := box27924_14_gram28_run0Rows.map Grid.ofRows
private theorem box27924_14_gram28_run0_eq : (box27924_14_gram27_left.bind (run row27924Orientation.signs 26 0xa295a2659265a58465b3957385739273a56296526352a2818471a5415341b3975287a18465b39783857392738173b75363524371)) = box27924_14_gram28_run0 := by decide +kernel

private theorem box27924_14_gram28_run : box27924_14_gram27_left.bind (run row27924Orientation.signs 26 0xa295a2659265a58465b3957385739273a56296526352a2818471a5415341b3975287a18465b39783857392738173b75363524371) = box27924_14_gram28_run0 :=
  box27924_14_gram28_run0_eq

def box27924_14_gram28 : Tree 12 := .close 26 0xa295a2659265a58465b3957385739273a56296526352a2818471a5415341b3975287a18465b39783857392738173b75363524371
private theorem box27924_14_gram28_checked : box27924_14_gram28.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram28_run (by decide +kernel)

private def box27924_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram27_right.bind (run row27924Orientation.signs 17 0xa154a562a1626152a281a541213061a85287a18465b3857382738173635232718621))).map Grid.toRows)
private def box27924_14_gram29_run0 : Option (Grid 12) := box27924_14_gram29_run0Rows.map Grid.ofRows
private theorem box27924_14_gram29_run0_eq : (box27924_14_gram27_right.bind (run row27924Orientation.signs 17 0xa154a562a1626152a281a541213061a85287a18465b3857382738173635232718621)) = box27924_14_gram29_run0 := by decide +kernel

private theorem box27924_14_gram29_run : box27924_14_gram27_right.bind (run row27924Orientation.signs 17 0xa154a562a1626152a281a541213061a85287a18465b3857382738173635232718621) = box27924_14_gram29_run0 :=
  box27924_14_gram29_run0_eq

def box27924_14_gram29 : Tree 12 := .close 17 0xa154a562a1626152a281a541213061a85287a18465b3857382738173635232718621
private theorem box27924_14_gram29_checked : box27924_14_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram29_run (by decide +kernel)

def box27924_14_gram27 : Tree 12 := .split 45 0x65b36352615265b36352b39765b38273b7538672213063203210b3978273b75365b276526352605221303210b397528781758573b2738273b753b25321303210b397859395735073b75353412130321054714371827132717031 3 7 (56340781359807) box27924_14_gram28 box27924_14_gram29
private theorem box27924_14_gram27_checked : box27924_14_gram27.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram27_run box27924_14_gram27_left_eq box27924_14_gram27_right_eq box27924_14_gram28_checked box27924_14_gram29_checked

private def box27924_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram26_right.bind (run row27924Orientation.signs 14 0xb397b753b397b753b397b75384715341a0414031b897817354714371))).map Grid.toRows)
private def box27924_14_gram30_run0 : Option (Grid 12) := box27924_14_gram30_run0Rows.map Grid.ofRows
private theorem box27924_14_gram30_run0_eq : (box27924_14_gram26_right.bind (run row27924Orientation.signs 14 0xb397b753b397b753b397b75384715341a0414031b897817354714371)) = box27924_14_gram30_run0 := by decide +kernel

private theorem box27924_14_gram30_run : box27924_14_gram26_right.bind (run row27924Orientation.signs 14 0xb397b753b397b753b397b75384715341a0414031b897817354714371) = box27924_14_gram30_run0 :=
  box27924_14_gram30_run0_eq

private def box27924_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram30_run0 0 0 3 7 (56340781359807) false).map Grid.toRows)
private def box27924_14_gram30_left : Option (Grid 12) := box27924_14_gram30_leftRows.map Grid.ofRows
private theorem box27924_14_gram30_left_eq : splitChild? row27924Orientation.signs box27924_14_gram30_run0 0 0 3 7 (56340781359807) false = box27924_14_gram30_left := by decide +kernel

private def box27924_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram30_run0 0 0 3 7 (56340781359807) true).map Grid.toRows)
private def box27924_14_gram30_right : Option (Grid 12) := box27924_14_gram30_rightRows.map Grid.ofRows
private theorem box27924_14_gram30_right_eq : splitChild? row27924Orientation.signs box27924_14_gram30_run0 0 0 3 7 (56340781359807) true = box27924_14_gram30_right := by decide +kernel

private def box27924_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram30_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b273927391732173b753b453ba43a7913270b397b475a184978391738173b75343717031))).map Grid.toRows)
private def box27924_14_gram31_run0 : Option (Grid 12) := box27924_14_gram31_run0Rows.map Grid.ofRows
private theorem box27924_14_gram31_run0_eq : (box27924_14_gram30_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b273927391732173b753b453ba43a7913270b397b475a184978391738173b75343717031)) = box27924_14_gram31_run0 := by decide +kernel

private theorem box27924_14_gram31_run : box27924_14_gram30_left.bind (run row27924Orientation.signs 23 0x21a9a2b6ba84a174b873b273927391732173b753b453ba43a7913270b397b475a184978391738173b75343717031) = box27924_14_gram31_run0 :=
  box27924_14_gram31_run0_eq

def box27924_14_gram31 : Tree 12 := .close 23 0x21a9a2b6ba84a174b873b273927391732173b753b453ba43a7913270b397b475a184978391738173b75343717031
private theorem box27924_14_gram31_checked : box27924_14_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram31_run (by decide +kernel)

private def box27924_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram30_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6ba84a174b873b27392739173b753a79184715341ba903270b397b097b475a184a08497839173817390738073b753437132717031))).map Grid.toRows)
private def box27924_14_gram32_run0 : Option (Grid 12) := box27924_14_gram32_run0Rows.map Grid.ofRows
private theorem box27924_14_gram32_run0_eq : (box27924_14_gram30_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6ba84a174b873b27392739173b753a79184715341ba903270b397b097b475a184a08497839173817390738073b753437132717031)) = box27924_14_gram32_run0 := by decide +kernel

private theorem box27924_14_gram32_run : box27924_14_gram30_right.bind (run row27924Orientation.signs 29 0x312021a9a2b6ba84a174b873b27392739173b753a79184715341ba903270b397b097b475a184a08497839173817390738073b753437132717031) = box27924_14_gram32_run0 :=
  box27924_14_gram32_run0_eq

def box27924_14_gram32 : Tree 12 := .close 29 0x312021a9a2b6ba84a174b873b27392739173b753a79184715341ba903270b397b097b475a184a08497839173817390738073b753437132717031
private theorem box27924_14_gram32_checked : box27924_14_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram32_run (by decide +kernel)

def box27924_14_gram30 : Tree 12 := .split 14 0xb397b753b397b753b397b75384715341a0414031b897817354714371 3 7 (56340781359807) box27924_14_gram31 box27924_14_gram32
private theorem box27924_14_gram30_checked : box27924_14_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram30_run box27924_14_gram30_left_eq box27924_14_gram30_right_eq box27924_14_gram31_checked box27924_14_gram32_checked

def box27924_14_gram26 : Tree 12 := .split 6 0x213092874375978353713271 1 7 (-102218815325383) box27924_14_gram27 box27924_14_gram30
private theorem box27924_14_gram26_checked : box27924_14_gram26.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram26_run box27924_14_gram26_left_eq box27924_14_gram26_right_eq box27924_14_gram27_checked box27924_14_gram30_checked

def box27924_14_gram18 : Tree 12 := .split 1 0x5471 3 7 (47153308326108) box27924_14_gram19 box27924_14_gram26
theorem box27924_14_gram18_checked : box27924_14_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram18_run box27924_14_gram18_left_eq box27924_14_gram18_right_eq box27924_14_gram19_checked box27924_14_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
